import JabinWang.LogReference

/-!
# Logarithmic differentiation with a transport remainder

The time derivative of the logarithm is locally integrable by the
positive lower bound on the reference density. Its difference from a
field with controlled moments is controlled by a spatial
envelope. This separation leaves the spatial chain rules unchanged.
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Properties of derivative bounds used by the logarithmic chain rule.
They apply to both exponential moments and finite spatial powers. -/
structure DerivativeClass (d : ℕ) where
  holds : (ℝ × Cell d → ℝ) → Prop
  measurable : ∀ {f}, holds f → Measurable f
  locallyIntegrable : ∀ {f}, holds f → LocallyIntegrable f (cellTimeVolume d)
  div : ∀ {f g : ℝ × Cell d → ℝ} {c : ℝ}, holds f → Measurable g → 0 < c →
    (∀ z, c ≤ g z) → holds (fun z => f z / g z)
  sub : ∀ {f g : ℝ × Cell d → ℝ} {B : ℝ}, holds f → Measurable g →
    (∀ z, ‖g z‖ ≤ B) → holds (fun z => f z - g z)

/-- The original exponential-moment criterion. -/
def exponentialClass (d : ℕ) : DerivativeClass d where
  holds := HasLocalExpMoment
  measurable h := h.1
  locallyIntegrable h := h.locallyIntegrable
  div h hm hc hb := h.div_of_pos hm hc hb
  sub h hm hb := h.sub_of_bound hm hb

/-- Weak logarithmic derivatives with a spatial error bound on the
part of the time derivative coming from the drift. -/
structure MaterialLog (r : ℝ → Cell d → ℝ) (P : ℝ → InteractionFields (Cell d) d)
    (e : Fin d → E) (R : ReferenceEquation (Cell d) E)
    (p : ℝ × Cell d → ℝ) (b : Cell d → ℝ) (L : DerivativeClass d := exponentialClass d) : Prop where
  derivatives : PeriodicDerivatives (fun z => Real.log (r z.1 z.2))
    (ParticleTest.logData r P e R).dt (logComponent r P) (ParticleTest.logData r P e R).hessian
  bounded : ∃ C, ∀ z : ℝ × Cell d, ‖Real.log (r z.1 z.2)‖ ≤ C
  gradient : ∃ B, ∀ j z, ‖logComponent r P j z‖ ≤ B
  time : L.holds p
  hessian : ∀ k, L.holds ((ParticleTest.logData r P e R).hessian k)
  measurable_grad : ∀ j, Measurable (logComponent r P j)
  time_measurable : Measurable (ParticleTest.logData r P e R).dt
  error : ∀ᵐ z ∂cellTimeVolume d, ‖(ParticleTest.logData r P e R).dt z - p z‖ ≤ b z.2

variable {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {e : Fin d → E} {R : ReferenceEquation (Cell d) E} {p : ℝ × Cell d → ℝ}
  {b : Cell d → ℝ} {c C B : ℝ}

/-- The chain and quotient rules preserve the derivative class. -/
theorem materialLog_of_class (L : DerivativeClass d) (he : Orthonormal ℝ e)
    (hd : PeriodicDerivatives (Function.uncurry r) (Function.uncurry R.dt)
      (fun j z => (P z.1).grad j z.2) (fun k z => (P z.1).hess k z.2))
    (hc : 0 < c) (hlo : ∀ z : ℝ × Cell d, c ≤ r z.1 z.2)
    (hhi : ∀ z : ℝ × Cell d, r z.1 z.2 ≤ C)
    (hB : ∀ j (z : ℝ × Cell d), ‖(P z.1).grad j z.2‖ ≤ B)
    (hm : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (ha : Measurable (Function.uncurry R.dt))
    (hH : ∀ k, L.holds (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (hp : L.holds p)
    (herr : ∀ᵐ z ∂cellTimeVolume d, ‖(ParticleTest.logData r P e R).dt z - p z‖ ≤ b z.2) :
    MaterialLog r P e R p b L := by
  have hpos (z : ℝ × Cell d) := hc.trans_le (hlo z)
  have hmg (j : Fin d) : Measurable (logComponent r P j) :=
    (hm j).div hd.continuous.measurable
  have hmt : Measurable (ParticleTest.logData r P e R).dt :=
    ha.div hd.continuous.measurable
  have ht : LocallyIntegrable (ParticleTest.logData r P e R).dt (cellTimeVolume d) := by
    refine (hd.time_integrable.smul c⁻¹).mono hmt.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖R.dt z.1 z.2 / r z.1 z.2‖ ≤ ‖c⁻¹ • R.dt z.1 z.2‖
    rw [norm_div, Real.norm_of_nonneg (hpos z).le, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hc).le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hc (hlo z)
  have hg (j : Fin d) (z) : ‖logComponent r P j z‖ ≤ B / c := by
    rw [logComponent, norm_div, Real.norm_of_nonneg (hpos z).le]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hc (hlo z)).trans
      (div_le_div_of_nonneg_right (hB j z) hc.le)
  have hess (k : Fin (d * d)) : L.holds ((ParticleTest.logData r P e R).hessian k) := by
    rw [show (ParticleTest.logData r P e R).hessian k = _ from
      funext (logHessian_eq_components (r := r) (P := P) (R := R) he k)]
    refine L.sub (L.div (hH k) hd.continuous.measurable hc hlo)
      ((hmg _).mul (hmg _)) (B := (B / c) * (B / c)) ?_
    intro z
    rw [norm_mul]
    exact mul_le_mul (hg _ z) (hg _ z) (norm_nonneg _)
      ((norm_nonneg _).trans (hg (finProdFinEquiv.symm k).2 z))
  refine ⟨?_, ⟨max (-Real.log c) (Real.log C), ?_⟩, ⟨B / c, hg⟩, hp, hess, hmg, hmt, herr⟩
  · refine ⟨hd.continuous.log (fun z => (hpos z).ne'), ?_, ht, ?_,
      fun k => L.locallyIntegrable (hess k),
      hd.time.log hd.continuous hd.time_integrable hc hlo hhi,
      fun j => (hd.grad j).log hd.continuous (hd.grad_integrable j) hc hlo hhi, ?_⟩
    · exact fun a z => congrArg Real.log (hd.periodic a z)
    · intro j
      exact (locallyIntegrable_const (B / c)).mono (hmg j).aestronglyMeasurable
        (ae_of_all _ fun z => (hg j z).trans (Real.le_norm_self _))
    · intro k
      let j := finProdFinEquiv.symm k
      rw [show (ParticleTest.logData r P e R).hessian k = _ from
        funext (logHessian_eq_components (r := r) (P := P) (R := R) he k)]
      exact (hd.hess k).div (hd.grad j.2) hd.continuous (hd.grad_integrable j.2)
        (hd.grad_integrable j.1) (hd.hess_integrable k) hc hlo (hB j.2)
  · intro z
    rw [Real.norm_eq_abs, abs_le, neg_le]
    exact ⟨(neg_le_neg (Real.log_le_log hc (hlo z))).trans (le_max_left _ _),
      (Real.log_le_log (hpos z) (hhi z)).trans (le_max_right _ _)⟩

/-- Apply the weak logarithm and quotient rules to the reference density.
Only the Hessian and the specified part of the logarithmic time derivative
require exponential estimates. -/
theorem materialLog_of_derivatives (he : Orthonormal ℝ e)
    (hd : PeriodicDerivatives (Function.uncurry r) (Function.uncurry R.dt)
      (fun j z => (P z.1).grad j z.2) (fun k z => (P z.1).hess k z.2))
    (hc : 0 < c) (hlo : ∀ z : ℝ × Cell d, c ≤ r z.1 z.2)
    (hhi : ∀ z : ℝ × Cell d, r z.1 z.2 ≤ C)
    (hB : ∀ j (z : ℝ × Cell d), ‖(P z.1).grad j z.2‖ ≤ B)
    (hm : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (ha : Measurable (Function.uncurry R.dt))
    (hH : ∀ k, HasLocalExpMoment (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (hp : HasLocalExpMoment p)
    (herr : ∀ᵐ z ∂cellTimeVolume d, ‖(ParticleTest.logData r P e R).dt z - p z‖ ≤ b z.2) :
    MaterialLog r P e R p b :=
  materialLog_of_class (exponentialClass d) he hd hc hlo hhi hB hm ha hH hp herr

end JabinWang
