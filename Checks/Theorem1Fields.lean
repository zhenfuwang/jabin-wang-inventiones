import JabinWang.Theorem1Fields

/-!
# Concrete checks for the estimates from fields
-/

namespace JabinWang.Checks
open MeasureTheory Finset JabinWang.InteractionFields

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The centered Hessian contraction need not vanish pointwise. Here the
uncentered columns have integral zero and the row correction subtracts
the average of a bounded, possibly noncentered function. -/
example {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha0 : (∫ x, a x ∂μ) = 0) (hA : LpGrowth μ (fun x => |a x|) 1)
    (hb1 : ∀ x, |b x| ≤ 1) (y : X) :
    (∫ z, (b y - ∫ x, b x ∂μ) * a z ∂μ) = 0 := by
  let V := fun (_ : Fin 1) (_ : X) (w : X) => b w
  let H := fun (_ : Fin 1) (z : X) => a z
  have h := centered_matrix_column (μ := μ) (ν := μ) (V := V) (H := H) (A := 1) (B := 1)
    (fun _ => hb.comp measurable_snd) (fun _ _ w => hb1 w) (fun _ => ha)
    (by simpa [H] using hA) (fun w => by simp [V, H, integral_const_mul, ha0]) y
  simpa [rowFluctuation, V, H] using h

/-- The constant matrix has a nonzero uniform bound but zero fluctuation.
This checks the full path from fields and weak identities to the final
estimate for any number of particles, including one. -/
example {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    particleEntropy μ (fun _ : Fin N → X => 1) (fun _ => 1) ≤
      Real.exp (theorem1Constant 1 1 0 0 1 0 0 * (1 + 1 ^ 2) * t) * (1 / (N : ℝ)) := by
  let ρ := fun (_ : ℝ) (_ : Fin N → X) => (1 : ℝ)
  let r := fun (_ : ℝ) (_ : X) => (1 : ℝ)
  let u := fun (_ : Fin N) (_ : ℝ × (Fin N → X)) => (0 : ℝ)
  let e := fun _ : Fin 1 => (1 : ℝ)
  let P : ℝ → InteractionFields X 1 := fun _ =>
    ⟨fun _ _ _ => 1, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
  let J : ℝ → WeakIntegrals := fun _ => ⟨0, 0, 0, 0, 0⟩
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [e, Subsingleton.elim i j]
  have hH (s : ℝ) : particleEntropy μ (ρ s) (r s) = 0 := by
    simp [particleEntropy, normalizedRelativeEntropy, productDensity, ρ, r]
  have hv : referenceScore (N := N) e r P = u := by
    funext i z
    simp [referenceScore, P, u]
  have hw : empiricalPotential (N := N) e P = u := by
    funext i z
    simp [empiricalPotential, P, empiricalRowMean, u]
  have hI (s : ℝ) : reducedInteraction μ ρ r u e P s = 0 := by
    simp [reducedInteraction, spatialInteraction, interaction, scoreFluctuation, P, u,
      referenceScore, pairAverage, meanInteraction, pairSum, tensorKernel, rowFluctuation]
  have hp (s : ℝ) : (P s).Bounds μ 1 0 0 := by
    constructor
    · exact fun _ => measurable_const
    · simp [P]
    · exact fun _ => measurable_const
    · simp [P]
    · simp [P]
    · exact fun _ => measurable_const
    · simp only [P, abs_zero, sum_const_zero]
      exact fun _ _ => ⟨MemLp.zero, by simp⟩
    · simp [P]
  have hs (s : ℝ) : WeakFieldStep (Measure.pi fun _ => μ) ρ
      (fun q => productDensity N (r q)) u (referenceScore e r P) (empiricalPotential e P)
      (reducedInteraction μ ρ r u e P) 1 1 s 0 (J s) := by
    rw [hv, hw]
    constructor
    · constructor <;> simp [ρ, r, productDensity]
    · exact fun _ => MemLp.zero
    · exact fun _ => MemLp.zero
    · exact fun _ => MemLp.zero
    all_goals simp [J, scoreEnergy, scoreCross, u, logPairing, productDensity, ρ, r, hI]
  have h := theorem1_of_field_identities (ν := μ) (ρ := ρ) (r := r) (u := u) (P := P) (J := J)
    (β := 1) (σN := 1) (σ := 1) (c := 1) (K := 1) (G := 0) (D := 0) (E₀ := 0) (A := 0)
    hN ht zero_lt_one le_rfl zero_le_one le_rfl le_rfl zero_lt_one le_rfl he
    measurable_const (fun _ _ => zero_le_one) (by simp [ρ]) (by simp [r, measurable_const])
    (by simp [ρ, logPairing]) (fun s _ => hp s)
    (by simp_rw [hH]; exact intervalIntegrable_const)
    (by rw [funext hI]; exact intervalIntegrable_const) (fun s _ => hs s)
  rw [hH 0] at h ⊢
  simpa only [zero_add, sub_self, abs_zero, mul_zero, add_zero] using h

end JabinWang.Checks
