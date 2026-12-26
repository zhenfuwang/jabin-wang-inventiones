import JabinWang.KernelReduction
import JabinWang.FisherTime

/-!
# Coordinate fields and the spatial Fisher information

Use the same reference gradient and bounded potential in the weak
identities and in the interaction reduction. All empirical means include
the particle itself.
-/

namespace JabinWang
open MeasureTheory Finset

variable {X E : Type*} {N d : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {K G A c β : ℝ}

namespace InteractionFields

/-- Reference logarithmic gradient in the selected orthonormal coordinates. -/
noncomputable def referenceScore (e : Fin d → E) (r : ℝ → X → ℝ)
    (P : ℝ → InteractionFields X d) (i : Fin N) (z : ℝ × (Fin N → X)) : E :=
  ∑ k, ((P z.1).grad k (z.2 i) / r z.1 (z.2 i)) • e k

/-- Empirical average of the bounded representative of the kernel divergence. -/
noncomputable def empiricalPotential (e : Fin d → E) (P : ℝ → InteractionFields X d)
    (i : Fin N) (z : ℝ × (Fin N → X)) : E :=
  ∑ k, empiricalRowMean ((P z.1).U k) i z.2 • e k

private theorem norm_coordinate_sum (he : Orthonormal ℝ e) {a : Fin d → ℝ}
    (ha : ∀ k, |a k| ≤ K) : ‖∑ k, a k • e k‖ ≤ d * K := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun k _ => ?_ : ∀ k ∈ univ,
    ‖a k • e k‖ ≤ K)).trans_eq ?_)
  · simpa [norm_smul, he.norm_eq_one] using ha k
  · simp

variable [MeasurableSpace X] {ν : Measure X} {P : ℝ → InteractionFields X d}
  {r : ℝ → X → ℝ} {s : ℝ}

/-- The weak identities and the entropy budget use only these bounds.
Control of the Hessian is handled separately by the interaction estimate. -/
structure FirstOrderBounds (D : InteractionFields X d) (K G : ℝ) : Prop where
  matrix_meas : ∀ k, Measurable (Function.uncurry (D.V k))
  matrix_bound : ∀ k z y, |D.V k z y| ≤ K
  vector_meas : ∀ k, Measurable (Function.uncurry (D.U k))
  vector_bound : ∀ k z y, |D.U k z y| ≤ K
  gradient_bound : ∀ j x, |D.grad j x| ≤ G

theorem Bounds.firstOrder {D : InteractionFields X d} (h : D.Bounds ν K G A) :
    D.FirstOrderBounds K G :=
  ⟨h.matrix_meas, h.matrix_bound, h.vector_meas, h.vector_bound, h.gradient_bound⟩

theorem referenceScore_bound (he : Orthonormal ℝ e) (h : (P s).FirstOrderBounds K G)
    (hc : 0 < c) (hr : ∀ z, c ≤ r s z) (i : Fin N) (x : Fin N → X) :
    ‖referenceScore e r P i (s, x)‖ ≤ d * (G / c) := by
  apply norm_coordinate_sum he
  intro k
  rw [abs_div, abs_of_pos (hc.trans_le (hr _))]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hc (hr _)).trans
    (div_le_div_of_nonneg_right (h.gradient_bound k _) hc.le)

theorem empiricalPotential_bound (he : Orthonormal ℝ e) (h : (P s).FirstOrderBounds K G)
    (i : Fin N) (x : Fin N → X) :
    ‖empiricalPotential e P i (s, x)‖ ≤ d * K := by
  apply norm_coordinate_sum he
  intro k
  rw [empiricalRowMean, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    div_le_iff₀ (Nat.cast_pos.mpr i.pos : (0 : ℝ) < N)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h.vector_bound k _ _).trans_eq ?_)
  simp [mul_comm]

/-- The expression for the interaction under the particle law, written
using its density relative to the reference product law. -/
noncomputable def spatialInteraction (D : InteractionFields X d) (ν : Measure X)
    (ρ : (Fin N → X) → ℝ) (r : X → ℝ) (e : Fin d → E) (w : Fin N → (Fin N → X) → E) : ℝ :=
  D.interaction (ν.withDensity fun z => ENNReal.ofReal (r z)) r
    (fun x => ρ x / productDensity N r x) e w

/-- The normalized relative Fisher information in the interaction estimate
agrees with the spatial quantity in the time integral. -/
theorem spatial_reduction [SigmaFinite ν] {ρ : ℝ → (Fin N → X) → ℝ}
    {w : Fin N → ℝ × (Fin N → X) → E} {I M : ℝ}
    (he : Orthonormal ℝ e) (hβ : 0 < β) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hc : 0 < c) (hr : ∀ z, c ≤ r s z) (hrm : Measurable (r s)) (hm : ∫ z, r s z ∂ν = 1)
    (h : (P s).Bounds ν K G A)
    (hend : EntropyEndpoint (Measure.pi fun _ => ν) (ρ s) (productDensity N (r s)))
    (hmρ : ∫ x, ρ s x ∂(Measure.pi fun _ => ν) = 1)
    (hw : ∀ i, Integrable (fun x => ρ s x * ‖w i (s, x)‖ ^ 2) (Measure.pi fun _ => ν))
    (hi : I = (P s).spatialInteraction ν (ρ s) (r s) e (fun i x => w i (s, x)))
    (hM : interactionConstant d β (G / c) (max 1 (1 / c) * A) ≤ M) :
    InteractionReduction ν (ρ s) (r s) I (spatialFisher (Measure.pi fun _ => ν) ρ w s) β
      (M * (K + K ^ 2)) := by
  let μ := ν.withDensity fun z => ENNReal.ofReal (r s z)
  let f := fun x => ρ s x / productDensity N (r s) x
  have hprod := withDensity_productDensity N (fun z => hc.le.trans (hr z)) hrm hm
  have hmass := integral_productDensity N hm
  have hf := finiteEntropyDensity_ratio hend.nonneg hend.reference_nonneg hmρ hmass
    hend.support hend.integrable_log_ratio
  rw [hprod] at hf
  have hratio (i : Fin N) := ratio_change hend.reference_nonneg hmass hend.support
    (fun x => ‖w i (s, x)‖ ^ 2)
  simp_rw [hprod] at hratio
  have hw' (i : Fin N) : Integrable (fun x => f x * ‖w i (s, x)‖ ^ 2)
      (Measure.pi fun _ => μ) := (hratio i).2.mpr (hw i)
  have hF : relativeFisher μ f (fun i x => w i (s, x)) =
      spatialFisher (Measure.pi fun _ => ν) ρ w s := by
    unfold relativeFisher spatialFisher
    congr 1
    exact sum_congr rfl fun i _ => (hratio i).1
  rw [hi, ← hF]
  obtain ⟨hn, B, C, hb, hbc⟩ := reduction (u := fun i x => w i (s, x))
    he hβ hK hA hc hr hrm hm h hf hw'
  exact ⟨hn, B, C, hb, hbc.trans (mul_le_mul_of_nonneg_right hM (by positivity))⟩

end InteractionFields
end JabinWang
