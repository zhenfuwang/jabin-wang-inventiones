import JabinWang.ComparisonProfile

/-!
# The full logarithmic jet of a smooth periodic comparison density
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

namespace Profile

theorem log_test (h : Profile r c G) :
    Test (fun z : ℝ × Cell d => Real.log (r z.1 z.2)) :=
  ⟨h.test.smooth.log fun z => (h.pos z.1 z.2).ne',
    fun b z => congrArg Real.log (h.test.periodic b z)⟩

theorem log_time (h : Profile r c G) (a x) :
    timeDerivative (fun z : ℝ × Cell d => Real.log (r z.1 z.2)) (a, x) =
      deriv (fun b => r b x) a / r a x := by
  have hd : DifferentiableAt ℝ (fun b => r b x) a :=
    (h.test.smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) a
  exact (h.log_test.time _ _).trans (deriv.log hd (h.pos a x).ne')

theorem log_grad (h : Profile r c G) (a : ℝ) (j : Fin d) :
    (fun x => spacePartial j (fun z : ℝ × Cell d => Real.log (r z.1 z.2)) (a, x)) =
      logScore (r a) j :=
  h.log_test.partial a j

/-- The two derivative indices need not coincide. The mixed terms
are used to test the singular matrix potential. -/
theorem log_mixed (h : Profile r c G) (a) (i j : Fin d) (x) :
    cellPartial j (logScore (r a) i) x =
      cellPartial j (cellPartial i (r a)) x / r a x -
        cellPartial j (r a) x / r a x * (cellPartial i (r a) x / r a x) := by
  have hr := h.slice a
  have hg := (Inviscid.log_test hr (h.pos a)).partial i
  have hid : (fun y => r a y * logScore (r a) i y) = cellPartial i (r a) := by
    funext y
    rw [logScore_eq hr (h.pos a), mul_div_cancel₀ _ (h.pos a y).ne']
  have he : cellPartial j (cellPartial i (r a)) x =
      cellPartial j (r a) x * logScore (r a) i x + r a x * cellPartial j (logScore (r a) i) x := by
    calc
      _ = cellPartial j (fun y => r a y * logScore (r a) i y) x := by rw [hid]
      _ = _ := by
        change PeriodicTest (logScore (r a) i) at hg
        simp only [cellPartial, fderiv_fun_mul (hr.1.differentiable (by simp) x)
          (hg.1.differentiable (by simp) x), ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
  rw [he, logScore_eq hr (h.pos a) i x]
  field_simp [(h.pos a x).ne']
  ring

theorem log_data (h : Profile r c G) (he : Orthonormal ℝ e) (W U F f) :
    classicalTest e (fun z : ℝ × Cell d => Real.log (r z.1 z.2)) =
      ParticleTest.logData r (fields W U r) e (velocityData W U r e F f) := by
  simp only [classicalTest, ParticleTest.logData, ParticleTest.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · funext z
    exact h.log_time z.1 z.2
  · funext z
    refine Finset.sum_congr rfl fun j _ => congrArg (· • e j) ?_
    exact (congrFun (h.log_grad z.1 j) z.2).trans (logScore_eq (h.slice z.1) (h.pos z.1) j z.2)
  · funext k z
    let i := (finProdFinEquiv.symm k).1
    let j := (finProdFinEquiv.symm k).2
    have hl := congrFun ((h.log_test.derivative i).partial z.1 j) z.2
    rw [h.log_grad] at hl
    refine hl.trans ((h.log_mixed z.1 i j z.2).trans ?_)
    simp [sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he, fields, kernelFields,
      classicalFields, i, j]

end Profile

end RoughReference

end JabinWang
