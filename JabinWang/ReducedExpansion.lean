import JabinWang.ReducedCancellation
import JabinWang.CanonicalWord
import JabinWang.PairExpansion

/-!
# Equation (60) in the reduced form of Section 5.2
-/

namespace JabinWang

open Finset
variable {N p : ℕ} {I J : MultiIndex N p} {b c : Fin N}

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → X → ℝ} {g : X → ℝ}

/-- The two words must be relabeled simultaneously. Pair positions
are unchanged and equality of the integrals uses product symmetry. -/
theorem integral_pairProduct_permute (σ : Equiv.Perm (Fin N)) (I J : MultiIndex N p)
    (φ : X → X → ℝ) :
    (∫ x, pairProduct φ (σ ∘ I) (σ ∘ J) x ∂(Measure.pi fun _ => μ)) =
      ∫ x, pairProduct φ I J x ∂(Measure.pi fun _ => μ) :=
  (measurePreserving_piCongrLeft (fun _ : Fin N => μ) σ).symm.integral_comp' (pairProduct φ I J)

theorem sum_pairProduct_permute (σ : Equiv.Perm (Fin N)) (I : MultiIndex N p)
    (φ : X → X → ℝ) :
    (∑ J, ∫ x, pairProduct φ I J x ∂(Measure.pi fun _ => μ)) =
      ∑ J, ∫ x, pairProduct φ (σ ∘ I) J x ∂(Measure.pi fun _ => μ) := by
  let e : Equiv.Perm (MultiIndex N p) := Equiv.arrowCongr (Equiv.refl _) σ
  exact Fintype.sum_equiv e _ _ fun J => (integral_pairProduct_permute σ I J φ).symm

theorem sum_reduced_right (σ : Equiv.Perm (Fin N)) (hI : Reduced (σ ∘ I))
    (hc : DoubleCentered μ φ) (hi : ∀ J, Integrable (pairProduct φ (σ ∘ I) J)
      (Measure.pi fun _ => μ)) :
    (∑ J, ∫ x, pairProduct φ I J x ∂(Measure.pi fun _ => μ)) =
      ∑ J ∈ rightBlock N p (singletonCount I) (repeatedCount I),
        ∫ x, pairProduct φ (σ ∘ I) J x ∂(Measure.pi fun _ => μ) := by
  rw [sum_pairProduct_permute σ I]
  symm
  refine sum_subset (subset_univ _) fun J _ hj => lemma10 hI ?_ hc (hi J)
  rwa [singletonCount_permute,repeatedCount_permute]

/-- The sum still runs over every original left word. Reducing it and
reindexing the right words does not discard multiplicities of orbits. -/
theorem integral_pairSum_pow_reduced (hφ : Measurable (Function.uncurry φ))
    (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x)
    (hi : ∀ n : ℕ, Integrable (fun x => g x ^ n) μ)
    (hc : DoubleCentered μ φ) (N p : ℕ) :
    (∫ x : Fin N → X, pairSum φ x ^ p ∂(Measure.pi fun _ => μ)) =
      ∑ I : MultiIndex N p, ∑ J ∈ rightBlock N p (singletonCount I) (repeatedCount I),
        ∫ x, pairProduct φ (canonicalWord I) J x ∂(Measure.pi fun _ => μ) := by
  simp_rw [pairSum_pow]
  rw [integral_finset_sum _ (fun w _ => integrable_pairProduct hφ hg hb hi w.1 w.2),
    Fintype.sum_prod_type]
  exact sum_congr rfl fun I _ => sum_reduced_right (I := I) (canonicalPermutation I)
    (canonicalWord_spec I).reduced hc (integrable_pairProduct hφ hg hb hi (canonicalWord I))

end JabinWang
