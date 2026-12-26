import JabinWang

/-!
# Applying the regularity result with the quantifiers in Theorem 1

Start with the reference density and total velocity on the periodic cover.
The spatial derivatives are only required to exist at almost every time,
separately for each real exponent. This example uses no information on
the rate of growth of the Sobolev norms.
-/

namespace JabinWang.Examples
open MeasureTheory Set

variable {d : ℕ}

/-- An Lᵖ bound for a periodic scalar component at one time. -/
def periodicComponent (f : Cell d → ℝ) (p B : ℝ) : Prop :=
  Measurable f ∧ (∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ))) ∧
    MemLp f (ENNReal.ofReal p) (torusVolume d) ∧
    (eLpNorm f (ENNReal.ofReal p) (torusVolume d)).toReal ≤ B

private theorem component_at_succ {f : Cell d → ℝ} {B : ℝ}
    (h : periodicComponent f ((d + 1 : ℕ) : ℝ) B) : CellLp f B := by
  unfold periodicComponent at h
  rw [ENNReal.ofReal_natCast] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- No time-dependent derivative representatives are supplied in advance.
The common bound B(p) may depend arbitrarily on the exponent p. -/
theorem continuous_reference_of_all_exponents {r : ℝ → Cell d → ℝ}
    {b : Fin d → ℝ → Cell d → ℝ} {T c σ : ℝ} {B : ℝ → ℝ}
    (ht : 0 < T) (hB : ∀ p, 1 ≤ p → 0 ≤ B p)
    (hr : Measurable (Function.uncurry r)) (hi : LocallyIntegrable (r 0) volume)
    (hl : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume, c ≤ r s x)
    (hmass : ∀ᵐ s ∂volume.restrict (Icc 0 T), (∫ x, r s x ∂torusVolume d) = 1)
    (hw : ∀ p : ℝ, 1 ≤ p → ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ∃ D : InteractionFields (Cell d) d, SpatialDerivatives (r s) D ∧
        periodicComponent (r s) p (B p) ∧
        (∀ j, periodicComponent (D.grad j) p (B p)) ∧
        ∀ k, periodicComponent (D.hess k) p (B p))
    (hb : ∀ j, LocallyIntegrable (Function.uncurry (b j))
      ((volume.restrict (Icc 0 T)).prod volume))
    (heq : ReferenceFluxEquation r (fun j s x => r s x * b j s x) σ T) :
    let M := B ((d + 1 : ℕ) : ℝ)
    ∃ (v : ℝ → Cell d → ℝ) (Q : ℝ → InteractionFields (Cell d) d),
      ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) ∧
      v 0 =ᵐ[volume] r 0 ∧ (∀ᵐ s ∂volume.restrict (Icc 0 T), v s =ᵐ[volume] r s) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T), SpatialDerivatives (v s) (Q s)) ∧
      (∀ j, Measurable (fun z : ℝ × Cell d => (Q z.1).grad j z.2)) ∧
      (∀ k, Measurable (fun z : ℝ × Cell d => (Q z.1).hess k z.2)) ∧
      (∀ s j x, |(Q s).grad j x| ≤ sobolevGradientBound d M) ∧
      (∀ s, HessianL1 (Q s) M) ∧
      ∀ s ∈ Icc 0 T, (∀ x, c ≤ v s x) ∧ (∫ x, v s x ∂torusVolume d) = 1 := by
  classical
  intro M
  have hp : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  have hs : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∃ D, SpatialSobolev (r s) D M := by
    filter_upwards [hw _ hp] with s h
    obtain ⟨D, hd, hf, hg, hh⟩ := h
    exact ⟨D, component_at_succ hf, fun j => component_at_succ (hg j),
      fun k => component_at_succ (hh k), hd⟩
  let P := fun s => if h : ∃ D, SpatialSobolev (r s) D M then h.choose else ⟨0, 0, 0, 0⟩
  have h : SobolevSlab r P T c M := by
    refine ⟨hr, ?_, hl, hmass⟩
    filter_upwards [hs] with s hex
    simpa only [P, dif_pos hex] using hex.choose_spec
  obtain ⟨v, Q, hq, hv, _, h₀, he, hd, _, _, hm⟩ :=
    h.ofFlux ht (hB _ hp) hi heq (fun j => h.flux_integrable (hb j))
  exact ⟨v, Q, hv, h₀, he, hd, hq.grad, hq.hess, hq.gradient_bound, hq.hessian_bound, hm⟩

end JabinWang.Examples
