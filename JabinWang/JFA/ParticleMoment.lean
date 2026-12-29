import JabinWang.JFA.MomentPropagation

/-!
# A quantitative moment estimate for Proposition 1

The constant depends on the time horizon, the force and diffusivity
bounds, the moment order and the physical dimension. It is independent
of the number of particles and of the initial law.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {ι V Y : Type*} [Fintype ι]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {m : Measure Y} [SigmaFinite m] {X : Coordinates ι Y V}
  {p : ℝ → Y → ℝ} {b U : ℝ → Y → ι → V}
  {k M R τ T t : ℝ} {d : ℕ}

def momentFactor (d : ℕ) (k M R T : ℝ) :=
  3 * Real.exp (momentRate d k M R * T) * (3:ℝ)^k

theorem momentFactor_pos (d : ℕ) (k M R T : ℝ) : 0 < momentFactor d k M R T := by
  unfold momentFactor
  positivity

namespace KineticLaw

section Projected
variable {D : Boundary Y} {F : Phase V →L[ℝ] Phase V}
  (h : KineticLaw X m p b U τ T D) (hF : MomentView X D F) (e : OrthonormalBasis (Fin d) ℝ V)
  (hk : 0 ≤ k) (hM : 0 ≤ M) (hτ : τ ∈ Icc 0 R)
  (hb : ∀ s ∈ Icc 0 T, ∀ y i, ‖b s y i‖ ≤ M)

include h hF e hk hM hτ hb

theorem phase_moment_on (ht : t ∈ Icc 0 T) (i : ι)
    (hi : Integrable (fun y => phaseMoment k (F (X.site y i))) (laws m p 0)) :
    Integrable (fun y => phaseMoment k (F (X.site y i))) (laws m p t) ∧
    (∫ y, phaseMoment k (F (X.site y i)) ∂laws m p t) ≤
      momentFactor d k M R T * ∫ y, phaseMoment k (F (X.site y i)) ∂laws m p 0 := by
  have hj : Integrable (fun y => phasePower k (F (X.site y i))) (laws m p 0) := by
    refine (hi.const_mul ((3:ℝ)^k)).mono'
      ((phasePower_smooth _).continuous.comp (F.continuous.comp (X.read i).continuous)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (phasePower_pos k _).le]
    exact power_le_moment hk _
  obtain ⟨hu,hl⟩ := h.phase_power_on hF e hk hM hτ hb ht i hj
  have ht' : Integrable (fun y => phaseMoment k (F (X.site y i))) (laws m p t) := by
    refine (hu.const_mul 3).mono'
      ((phaseMoment_continuous hk).comp (F.continuous.comp (X.read i).continuous)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (phaseMoment_pos k _).le]
    exact moment_le_power hk _
  have h0 := integral_mono hj (hi.const_mul ((3:ℝ)^k)) (fun y => power_le_moment hk _)
  rw [integral_const_mul] at h0
  refine ⟨ht',(integral_mono ht' (hu.const_mul 3) (fun y => moment_le_power hk _)).trans ?_⟩
  rw [integral_const_mul,momentFactor,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left (hl.trans ?_) (by norm_num)
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
    (momentRate_nonneg d hk hM (hτ.1.trans hτ.2)))) h0
    (integral_nonneg fun _ => (phasePower_pos k _).le) (Real.exp_pos _).le

/-- Quantitative, closed-interval form of the moment conclusion of Proposition 1. -/
theorem moments_on (ht : t ∈ Icc 0 T)
    (hi : Integrable (siteSum X.site (phaseMoment k ∘ F)) (laws m p 0)) :
    Integrable (siteSum X.site (phaseMoment k ∘ F)) (laws m p t) ∧
    (∫ y, siteSum X.site (phaseMoment k ∘ F) y ∂laws m p t) ≤
      momentFactor d k M R T * ∫ y, siteSum X.site (phaseMoment k ∘ F) y ∂laws m p 0 := by
  have h0 (i : ι) : Integrable (fun y => phaseMoment k (F (X.site y i))) (laws m p 0) := by
    refine hi.mono' ((phaseMoment_continuous hk).comp (F.continuous.comp (X.read i).continuous)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (phaseMoment_pos k _).le]
    exact Finset.single_le_sum (f := fun j => phaseMoment k (F (X.site y j)))
      (fun _ _ => (phaseMoment_pos k _).le) (Finset.mem_univ i)
  have hu i := h.phase_moment_on hF e hk hM hτ hb ht i (h0 i)
  refine ⟨integrable_finset_sum _ (fun i _ => (hu i).1),?_⟩
  unfold siteSum
  simp only [Function.comp_apply]
  rw [integral_finset_sum _ (fun i _ => (hu i).1),integral_finset_sum _ (fun i _ => h0 i),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (hu i).2

end Projected

variable (h : KineticLaw X m p b U τ T) (e : OrthonormalBasis (Fin d) ℝ V)
  (hk : 0 ≤ k) (hM : 0 ≤ M) (hτ : τ ∈ Icc 0 R)
  (hb : ∀ s ∈ Icc 0 T, ∀ y i, ‖b s y i‖ ≤ M)

include h e hk hM hτ hb

theorem phase_moment (ht : t ∈ Icc 0 T) (i : ι)
    (hi : Integrable (fun y => phaseMoment k (X.site y i)) (laws m p 0)) :
    Integrable (fun y => phaseMoment k (X.site y i)) (laws m p t) ∧
    (∫ y, phaseMoment k (X.site y i) ∂laws m p t) ≤
      momentFactor d k M R T * ∫ y, phaseMoment k (X.site y i) ∂laws m p 0 :=
  h.phase_moment_on (.full X) e hk hM hτ hb ht i hi

/-- Quantitative, closed-interval form of the moment conclusion of Proposition 1. -/
theorem moments (ht : t ∈ Icc 0 T)
    (hi : Integrable (siteSum X.site (phaseMoment k)) (laws m p 0)) :
    Integrable (siteSum X.site (phaseMoment k)) (laws m p t) ∧
    (∫ y, siteSum X.site (phaseMoment k) y ∂laws m p t) ≤
      momentFactor d k M R T * ∫ y, siteSum X.site (phaseMoment k) y ∂laws m p 0 := by
  have hu := h.moments_on (MomentView.full X) e hk hM hτ hb ht
  rw [show phaseMoment k ∘ (ContinuousLinearMap.id ℝ (Phase V)) = phaseMoment k from rfl] at hu
  exact hu hi

end KineticLaw
end
end JabinWang.JFA
