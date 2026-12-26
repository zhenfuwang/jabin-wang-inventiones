import JabinWang.JointLimit
import JabinWang.SpaceTimeEntropy

/-!
# Entropy bounds on a representative of the weak solution

The entropy inequality controls the particle entropy at almost every
time. A uniform bound selects a jointly measurable representative. Dual
tests then extend a continuous upper estimate for relative entropy to
the entire closed interval, including both endpoints.
-/

namespace JabinWang
open MeasureTheory Set

variable {d N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ} {t : ℝ}

section Dissipation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E} {T : LiouvilleTests (Cell d) E N d}
  {drift : ℝ → TestData (Fin N → Cell d) E N → ℝ} {δ : ℝ → ℝ}
  {β σ σN K D G A : ℝ}

/-- Dissipation and the empirical divergence estimate give a single
entropy bound for all good time slices. -/
theorem EntropySolutionOnTests.uniformParticleEntropy
    (h : EntropySolutionOnTests (torusVolume d) ρ u σN t T drift R.divF δ)
    (hβ : 0 < β) (hσ : β ≤ σN) (hD : 0 ≤ D) (he : Orthonormal ℝ e)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s)) :
    UniformParticleEntropy ρ t := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  refine ⟨logPairing m (ρ 0) (ρ 0) + N * t * ((d * K) ^ 2 / (2 * β) + D), ?_⟩
  filter_upwards [h.entropy, h.particle, h.dissipation, hdata, ae_restrict_mem measurableSet_Icc]
    with s hent hu hd hk hs
  have hb := entropy_bound_of_dissipation hs hβ hσ hD he h.measurable h.nonneg h.mass hP
    hent hu hk.empirical hk.empirical_div hk.external hd hdiv
  exact ⟨hent, (Real.le_norm_self _).trans hb⟩

end Dissipation

/-- A continuous upper estimate holding almost everywhere holds at every
time for a jointly measurable representative with the original initial law.
The reference density is only controlled on the observation interval. -/
theorem JointWeakBalance.representative_bound {B : ℝ → ℝ}
    (h : JointWeakBalance ρ t) (hN : 0 < N) (ht : 0 < t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (he : UniformParticleEntropy ρ t)
    (hr : ∀ s ∈ Icc 0 t, (∀ x, 0 < r s x) ∧ Measurable (r s) ∧
      (∫ x, r s x ∂torusVolume d) = 1)
    (hlog : ContinuousOn (fun z : ℝ × Cell d => Real.log (r z.1 z.2)) (Icc 0 t ×ˢ univ))
    (hb : ∃ C, ∀ s ∈ Icc 0 t, ∀ x, ‖Real.log (r s x)‖ ≤ C)
    (hB : ContinuousOn B (Icc 0 t))
    (hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤ B s) :
    ∃ q, JointLimit ρ q t ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
      LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (r s)) (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, Integrable (fun x => q s x * Real.log (q s x / productDensity N (r s) x))
        (Measure.pi fun _ => torusVolume d) ∧ particleEntropy (torusVolume d) (q s) (r s) ≤ B s := by
  obtain ⟨q, hq, h₀, hagree⟩ := h.jointLimit ht hm hp hmass he
  obtain ⟨C, hC⟩ := hb
  let τ := fun s : ℝ => min t (max 0 s)
  let r' := fun s => r (τ s)
  have hτ (s) : τ s ∈ Icc 0 t := ⟨le_min ht.le (le_max_left _ _), min_le_left _ _⟩
  have hr' (s) (hs : s ∈ Icc 0 t) : r' s = r s := by
    simp only [r', τ, max_eq_right hs.1, min_eq_right hs.2]
  have htr : EntropyTraces q r' t := by
    refine ⟨hq.measurable, hq.nonneg, hq.mass, fun s _ => hr _ (hτ s),
      hq.jointTraceContinuous ht, ?_, ⟨C, fun z => hC _ (hτ z.1) z.2⟩⟩
    exact hlog.comp_continuous (f := fun z : ℝ × Cell d => (τ z.1, z.2))
      (by unfold τ; fun_prop) (fun z => ⟨hτ z.1, mem_univ _⟩)
  obtain ⟨_, hent⟩ := he
  have hi : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (fun x => q s x * Real.log (q s x)) (Measure.pi fun _ => torusVolume d) := by
    filter_upwards [hagree, hent] with s hs hs'
    refine hs'.1.congr ?_
    filter_upwards [hs] with x hx
    rw [hx]
  have hbound : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleEntropy (torusVolume d) (q s) (r' s) ≤ B s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hagree, hae] with s hs heq hle
    rw [hr' s hs]
    refine le_trans (le_of_eq ?_) hle
    unfold particleEntropy normalizedRelativeEntropy
    congr 1
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have hall := htr.extend hN ht hB hi hbound
  have hlsc := htr.lowerSemicontinuousOn hN (fun s hs => (hall s hs).1)
  refine ⟨q, hq, h₀, hagree, ?_, fun s hs => ?_⟩
  · intro s hs b hlt
    have hlt' : b < particleEntropy (torusVolume d) (q s) (r' s) := by
      rwa [hr' s hs]
    filter_upwards [hlsc s hs b hlt', self_mem_nhdsWithin] with u hu hu'
    simpa only [hr' u hu'] using hu
  · simpa only [hr' s hs] using hall s hs

end JabinWang
