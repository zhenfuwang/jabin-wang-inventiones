import JabinWang.JFA.LocalMass

/-!
# Compactness of tight families with a common spatial Lipschitz bound

All limits use the same ultrafilter as the time discretization. The
mass argument first localizes to compact sets, so it does not require
a global integrable envelope or a countably generated filter.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology
open Metric

variable {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [IsLocallyFiniteMeasure m]
    {l : Filter I} [l.NeBot] {u : I → Y → ℝ} {p : Y → ℝ}

def NoEscape (m : Measure Y) (u : I → Y → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ∀ i, (∫ y in Kᶜ, u i y ∂m) ≤ ε

theorem tight_variation (hu : ∀ i, Density m (u i)) (ht : NoEscape m u)
    (hp : Continuous p) (hpos : ∀ y, 0 ≤ p y)
    (hl : ∀ K : Set Y, IsCompact K → TendstoUniformlyOn u p l K) :
    Density m p ∧ Tendsto (fun i => variation m (u i) p) l (𝓝 0) := by
  have hi := fun i => (hu i).integrable
  have hn := fun i => (hu i).nonneg
  have hq := (local_mass_bound hi hn (fun i => (hu i).mass.le) hp hpos hl).1
  have hf (i) : Integrable (fun y => |u i y - p y|) m := ((hi i).sub hq).abs
  have hv : Tendsto (fun i => variation m (u i) p) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨K,hK,hb⟩ := ht (ε/4) (by positivity)
    have hk := hK.measurableSet
    have hq' := local_mass_bound (m := m.restrict Kᶜ) (fun i => (hi i).restrict)
      hn hb hp hpos hl
    have htail (i) : (∫ y in Kᶜ, |u i y - p y| ∂m) ≤ ε/4 + ε/4 := by
      refine (integral_mono (hf i).restrict ((hi i).restrict.add hq.restrict) ?_).trans ?_
      · intro y
        exact (abs_sub _ _).trans (by rw [Pi.add_apply,abs_of_nonneg (hn i y),abs_of_nonneg (hpos y)])
      · rw [integral_add' (hi i).restrict hq.restrict]
        exact add_le_add (hb i) hq'.2
    haveI : IsFiniteMeasure (m.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := m)⟩
    have hzero : TendstoUniformlyOn (fun i y => |u i y-p y|) (fun _ => 0) l K := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hl K hK) r hr] with i hi
      intro x hx
      simpa [Real.dist_eq,abs_sub_comm] using hi x hx
    have hc := uniform_integral (ae_restrict_mem (μ := m) hk) (fun i => (hf i).restrict)
      (integrable_zero _ _ _) hzero
    rw [integral_zero] at hc
    filter_upwards [hc.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/2))] with i he
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (variation_nonneg _ _ _),variation,
      ← integral_add_compl hk (hf i)]
    linarith only [he,htail i]
  have hmass : Tendsto (fun i => ∫ y, u i y ∂m) l (𝓝 (∫ y, p y ∂m)) := by
    apply (tendsto_const_nhds (x := ∫ y, p y ∂m)).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hv
    rw [dist_comm,Real.dist_eq,← integral_sub (hi i) hq]
    exact abs_integral_le_integral_abs
  exact ⟨⟨hp.measurable,hpos,tendsto_nhds_unique hmass
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hu i).mass.symm))⟩,hv⟩

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y] [IsLocallyFiniteMeasure m]
    [l.NeBot] in
theorem variation_weak (hu : ∀ i, Integrable (u i) m) (hp : Integrable p m)
    (h : Tendsto (fun i => variation m (u i) p) l (𝓝 0)) : Weak m l u p := by
  apply weak_of_bounded
  rintro φ hφ ⟨C,hC⟩
  apply tendsto_const_nhds.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun i => variation m (u i) p * C) ?_ ?_
  · intro i
    rw [dist_comm]
    exact observe_dist (hu i) hp (top_of_abs hφ hC) (ae_of_all _ hC)
  simpa using h.mul_const C


end
end JabinWang.JFA.Split
