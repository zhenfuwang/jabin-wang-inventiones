import JabinWang.EssentialCluster
import JabinWang.LogMoment

/-!
# Continuous observables along a trace filter

A fixed bounded observable controls the limiting pairing. Uniform
continuity on the product of the closed time interval and the closed
fundamental cell controls the change of the observable itself.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {p : (Fin N → Cell d) → ℝ} {t s : ℝ} {l : Filter ℝ}
  {φ : ℝ × (Fin N → Cell d) → ℝ}

theorem joint_closed_cell (N d : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin N => torusVolume d), x ∈ Icc (0 : Fin N → Cell d) 1 := by
  have hc : ∀ᵐ x ∂torusVolume d, x ∈ Icc (0 : Cell d) 1 := by
    unfold torusVolume
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      with x hx
    exact ⟨fun j => (hx j (mem_univ _)).1, fun j => (hx j (mem_univ _)).2.le⟩
  have hall : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => torusVolume d), ∀ i, x i ∈ Icc (0 : Cell d) 1 :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae hc
  exact hall.mono fun _ hx => ⟨fun i => (hx i).1, fun i => (hx i).2⟩

theorem tendsto_moving_pairing (hs : s ∈ Icc 0 t) (hl : l ≤ 𝓝[Icc 0 t] s)
    (hp : ∀ᶠ u in l, (∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ ρ u x) ∧
      (∫ x, ρ u x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hc : ContinuousOn φ (Icc 0 t ×ˢ univ))
    (hb : ∀ u ∈ Icc 0 t, BoundedObservable (fun x => φ (u, x)))
    (h : Tendsto (fun u => ∫ x, ρ u x * φ (s, x) ∂Measure.pi fun _ => torusVolume d)
      l (𝓝 (∫ x, p x * φ (s, x) ∂Measure.pi fun _ => torusVolume d))) :
    Tendsto (fun u => ∫ x, ρ u x * φ (u, x) ∂Measure.pi fun _ => torusVolume d)
      l (𝓝 (∫ x, p x * φ (s, x) ∂Measure.pi fun _ => torusVolume d)) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let K := Icc (0 : Fin N → Cell d) 1
  have hK : IsCompact (Icc 0 t ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous (hc.mono (prod_mono Subset.rfl (subset_univ K)))
  have ha : Tendsto id l (𝓝 s) := hl.trans nhdsWithin_le_nhds
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos hε)
  filter_upwards [hp, (show ∀ᶠ u in l, u ∈ Icc 0 t from hl self_mem_nhdsWithin),
    Metric.tendsto_nhds.mp ha δ hδ, Metric.tendsto_nhds.mp h _ (half_pos hε)]
    with u hρ hut hd hh
  have hi := integrable_of_integral_eq_one hρ.2
  have hm (v) (hv : v ∈ Icc 0 t) : Integrable (fun x => ρ u x * φ (v, x)) m :=
    (hb v hv).weighted hi
  refine (dist_triangle _ (∫ x, ρ u x * φ (s, x) ∂m) _).trans_lt
    (lt_of_lt_of_eq (add_lt_add_of_le_of_lt ?_ hh) (add_halves ε))
  rw [dist_eq_norm, ← integral_sub (hm u hut) (hm s hs)]
  refine (norm_integral_le_of_norm_le (hi.mul_const (ε / 2)) ?_).trans_eq ?_
  · filter_upwards [joint_closed_cell N d, hρ.1] with x hx hx'
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hx']
    apply mul_le_mul_of_nonneg_left _ hx'
    rw [← dist_eq_norm]
    exact (hdist (u, x) ⟨hut, hx⟩ (s, x) ⟨hs, hx⟩
      (by simpa [Prod.dist_eq, dist_nonneg] using hd)).le
  · rw [integral_mul_const, hρ.2, one_mul]

end JabinWang
