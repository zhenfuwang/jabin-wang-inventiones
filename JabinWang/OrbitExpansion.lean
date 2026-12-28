import JabinWang.ReducedExpansion
import JabinWang.ReducedOrbit

/-!
# The exact multiplicity of each reduced summand in (60)
-/

namespace JabinWang

open Finset
variable {N p : ℕ} {I J : MultiIndex N p} {b c : Fin N}

open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → X → ℝ} {g : X → ℝ}

/-- In (60) only the left index is restricted to canonical words.
The right index remains in the full block determined by the left one. -/
theorem integral_pairSum_pow_by_orbits (hφ : Measurable (Function.uncurry φ))
    (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x)
    (hi : ∀ n : ℕ, Integrable (fun x => g x ^ n) μ)
    (hc : DoubleCentered μ φ) (N p : ℕ) :
    (∫ x : Fin N → X, pairSum φ x ^ p ∂(Measure.pi fun _ => μ)) =
      ∑ I ∈ canonicalWords N p,
        (N.descFactorial (singletonCount I + repeatedCount I) : ℝ) *
          ∑ J ∈ rightBlock N p (singletonCount I) (repeatedCount I),
            ∫ x, pairProduct φ I J x ∂(Measure.pi fun _ => μ) := by
  let f (I : MultiIndex N p) :=
    ∑ J ∈ rightBlock N p (singletonCount I) (repeatedCount I),
      ∫ x, pairProduct φ I J x ∂(Measure.pi fun _ => μ)
  rw [integral_pairSum_pow_reduced hφ hg hb hi hc, ← sum_canonical f]
  refine sum_congr rfl fun I _ => ?_
  unfold f canonicalWord
  rw [singletonCount_permute,repeatedCount_permute]

/-- Counting the empty word works even when there are no particles. -/
theorem sum_orbit_sizes (N p : ℕ) :
    ∑ I ∈ canonicalWords N p,
      N.descFactorial (singletonCount I + repeatedCount I) = N ^ p := by
  have h := sum_canonical (N := N) (p := p) fun _ => 1
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h.symm
end JabinWang
