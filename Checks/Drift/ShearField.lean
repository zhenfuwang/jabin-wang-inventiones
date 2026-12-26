import JabinWang.ExternalTests

/-!
# A periodic shear with an integrable velocity

The field `(u(x₂), 0)` has zero distributional divergence on the flat
two-dimensional torus. Fubini reduces its action to a full period of a
horizontal derivative. The profile only needs to be integrable on one
period, and it may fail to be square integrable.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

/-- The standard coordinate directions for a two-dimensional velocity. -/
noncomputable def shearBasis : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ

theorem shearBasis_orthonormal : Orthonormal ℝ shearBasis :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal

theorem shearBasis_expansion (v : EuclideanSpace ℝ (Fin 2)) :
    v = ∑ j, ⟪v, shearBasis j⟫ • shearBasis j := by
  simpa only [shearBasis, EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_repr]
    using ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm

/-- Horizontal shear whose speed depends on the vertical coordinate. -/
noncomputable def shearField (u : ℝ → ℝ) (x : Cell 2) : EuclideanSpace ℝ (Fin 2) :=
  u (x 1) • shearBasis 0

theorem shearField_norm (u : ℝ → ℝ) (x : Cell 2) : ‖shearField u x‖ = ‖u (x 1)‖ := by
  rw [shearField, norm_smul, shearBasis_orthonormal.norm_eq_one, mul_one]

private theorem horizontal_integral {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) (y : ℝ) :
    (∫ x in Ico (0 : ℝ) 1, cellPartial 0 φ (MeasurableEquiv.finTwoArrow.symm (x, y))) = 0 := by
  let v : Cell 2 := Pi.single 0 1
  let z : Cell 2 := MeasurableEquiv.finTwoArrow.symm (0, y)
  have he (x : ℝ) : MeasurableEquiv.finTwoArrow.symm (x, y) = z + x • v := by
    funext j
    fin_cases j <;> simp [v, z]
  have hd (x : ℝ) : HasDerivAt (fun t => φ (z + t • v)) (cellPartial 0 φ (z + x • v)) x := by
    have hv : HasDerivAt (fun t : ℝ => z + t • v) v x := by
      simpa only [one_smul] using ((hasDerivAt_id' x).smul_const v).const_add z
    exact (hφ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hv
  have hc : Continuous (fun t : ℝ => cellPartial 0 φ (z + t • v)) :=
    (hφ.partial 0).1.continuous.comp (by fun_prop)
  have hp : φ (z + v) = φ z := by
    have hv : v = fun j => (((Pi.single 0 1 : Fin 2 → ℤ) j) : ℝ) := by
      ext j
      simp [v, Pi.single_apply, apply_ite]
    rw [hv, hφ.2 _ z]
  simp_rw [he]
  rw [restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  simp only [zero_smul, one_smul, add_zero, hp, sub_self]

variable {u : ℝ → ℝ}

/-- A profile outside L² gives a shear outside L² on the torus. -/
theorem shearField_not_memLp (hu : Measurable u)
    (hi : ¬ MemLp (fun x : Cell 2 => u (x 1)) 2 (torusVolume 2)) :
    ¬ MemLp (shearField u) 2 (torusVolume 2) := by
  intro h
  exact hi (h.congr_norm (hu.comp (measurable_pi_apply 1)).aestronglyMeasurable
    (ae_of_all _ (shearField_norm u)))

/-- Such a shear violates the essential velocity bound in the
bounded-field formulation of the entropy estimate. -/
theorem shearField_unbounded (hu : Measurable u)
    (hi : ¬ MemLp (fun x : Cell 2 => u (x 1)) 2 (torusVolume 2)) :
    ¬ ∃ B : ℝ, ∀ᵐ x ∂volume, ‖shearField u x‖ ≤ B := by
  rintro ⟨B, hB⟩
  refine hi (MemLp.of_bound (hu.comp (measurable_pi_apply 1)).aestronglyMeasurable B ?_)
  filter_upwards [ae_restrict_of_ae hB] with x hx
  exact (shearField_norm u x).symm.trans_le hx

/-- Fubini pairs a possibly singular profile with a smooth test derivative. -/
private theorem shear_action (hi : Integrable u (volume.restrict (Ico 0 1)))
    {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) :
    Integrable (fun x : Cell 2 => u (x 1) * cellPartial 0 φ x) (torusVolume 2) ∧
    (∫ x : Cell 2, u (x 1) * cellPartial 0 φ x ∂torusVolume 2) = 0 := by
  let m := (volume : Measure ℝ).restrict (Ico 0 1)
  haveI : IsProbabilityMeasure m := ⟨by simp [m]⟩
  have hm : torusVolume 2 = Measure.pi (fun _ : Fin 2 => m) :=
    Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ)) (fun _ => Ico 0 1)
  rw [hm]
  have hu := (measurePreserving_eval (fun _ : Fin 2 => m) 1).integrable_comp_of_integrable hi
  let G := fun x : Cell 2 => u (x 1) * cellPartial 0 φ x
  have hg : Integrable G (Measure.pi fun _ : Fin 2 => m) := by
    simpa only [G, Function.comp_apply, Function.eval, mul_comm] using
      hu.bdd_mul (hφ.partial 0).1.continuous.aestronglyMeasurable (hφ.partial 0).bounded
  refine ⟨hg, ?_⟩
  have hp := (measurePreserving_finTwoArrow m).symm MeasurableEquiv.finTwoArrow
  have hp' := hp.integrable_comp_of_integrable hg
  change (∫ x, G x ∂Measure.pi fun _ : Fin 2 => m) = 0
  rw [← hp.integral_comp' G]
  change (∫ z, (G ∘ MeasurableEquiv.finTwoArrow.symm) z ∂m.prod m) = 0
  rw [integral_prod_symm _ hp']
  have hrow (y : ℝ) : (∫ x, (G ∘ MeasurableEquiv.finTwoArrow.symm) (x, y) ∂m) = 0 := by
    change (∫ x, u y * cellPartial 0 φ (MeasurableEquiv.finTwoArrow.symm (x, y)) ∂m) = 0
    rw [integral_const_mul, horizontal_integral hφ y, mul_zero]
  simp_rw [hrow, integral_zero]

/-- Shear flow defines a periodic field with divergence zero, without a
boundedness or square integrability assumption on the velocity. -/
theorem shearField_divergence (hu : Measurable u)
    (hp : ∀ n : ℤ, Function.Periodic u (n : ℝ))
    (hi : Integrable u (volume.restrict (Ico 0 1))) :
    DistributionalDivergence (shearField u) 0 shearBasis 0 := by
  refine ⟨(hu.comp (measurable_pi_apply 1)).stronglyMeasurable.smul stronglyMeasurable_const,
    ?_, measurable_const, by simp, ?_⟩
  · intro n x
    simp only [shearField, Pi.add_apply, hp (n 1) (x 1)]
  · intro φ hφ
    simpa [shearField, real_inner_smul_left, orthonormal_iff_ite.mp shearBasis_orthonormal]
      using shear_action hi hφ

end JabinWang
