import JabinWang.JFA.MomentView
import JabinWang.EntropyDual

/-!
# Propagation of a phase moment at a single site

The exponential discount makes the tested expectation nonincreasing
relative to its initial value. Fatou gives the full moment at each
time, including the final time. No moment assumption is used on the
intermediate laws.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section

variable {ι V Y : Type*} [Fintype ι]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {C k M R τ T t : ℝ} {d : ℕ}

omit [InnerProductSpace ℝ V] in
theorem momentTest_bound (n : ℕ) (hk : 0 ≤ k) (hc : 0 ≤ C) (ht : 0 ≤ t) (z : Phase V) :
    ‖momentTest n k C (t,z)‖ ≤ (level n)⁻¹ ^ k := by
  change ‖Real.exp (-C * t) * capPower n k (phaseRadius z)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (capPower_pos n _ (phaseRadius_pos z)).le]
  exact (mul_le_of_le_one_left (capPower_pos n _ (phaseRadius_pos z)).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht))).trans
    (capPower_bound n hk (phaseRadius_pos z))

theorem momentVector_bound (n : ℕ) (hk : 0 ≤ k) (hc : 0 ≤ C) (ht : 0 ≤ t) (z : Phase V) :
    ‖momentVector n k C (t,z)‖ ≤ 2 * k * ((level n)⁻¹ ^ k) := by
  change ‖(-2 * Real.exp (-C*t) * capFirst n k (phaseRadius z)) • z.2‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_neg (by norm_num : (-2:ℝ) < 0),
    neg_neg,abs_of_pos (Real.exp_pos _),mul_assoc (_ * _)]
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
  have hu := (mul_le_mul_of_nonneg_left (speed_radius z) (abs_nonneg _)).trans
    (capFirst_bound n hk (phaseRadius_pos z))
  rw [mul_assoc (2:ℝ) k]
  exact mul_le_mul (mul_le_of_le_one_right (by norm_num) he)
    (hu.trans (mul_le_mul_of_nonneg_left (capPower_bound n hk (phaseRadius_pos z)) hk))
    (by positivity) (by norm_num)

omit [Fintype ι] in
theorem Coordinates.view_time (X : Coordinates ι Y V) (i : ι) (w : ℝ × Y) :
    (X.view i w).1 = w.1 := rfl

namespace KineticLaw
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  {m : Measure Y} [SigmaFinite m] {X : Coordinates ι Y V}
  {p : ℝ → Y → ℝ} {b U : ℝ → Y → ι → V}
section Projected
variable
  {D : Boundary Y} {F : Phase V →L[ℝ] Phase V}
  (h : KineticLaw X m p b U τ T D) (hF : MomentView X D F) (e : OrthonormalBasis (Fin d) ℝ V)
  (hk : 0 ≤ k) (hM : 0 ≤ M) (hτ : τ ∈ Icc 0 R)
  (hb : ∀ s ∈ Icc 0 T, ∀ y i, ‖b s y i‖ ≤ M)

include h hF e hk hM hτ hb

theorem moment_test_on (ht : t ∈ Icc 0 T) (n : ℕ) (i : ι) :
    pairing m p ((momentTest n k (momentRate d k M R) ∘ withTime F) ∘ X.view i) t ≤
      pairing m p ((momentTest n k (momentRate d k M R) ∘ withTime F) ∘ X.view i) 0 := by
  haveI := (h.path.restrict ht.2).finite
  let C := momentRate d k M R
  have hc := momentRate_nonneg d hk hM (hτ.1.trans hτ.2)
  let g := fun w : ℝ × Y => discounted d n k τ C (withTime F (X.view i w)) (b w.1 w.2 i)
  have hm' := (discounted_measurable (V := V) n d k τ C).comp
    (((withTime F).continuous.comp (X.view i).continuous).measurable.prodMk (h.drift i))
  have hm : Measurable g := by
    simp only [Function.comp_def,Function.uncurry_apply_pair] at hm'
    exact hm'
  have hu : ∀ᵐ w ∂flow m p t, g w ≤ 0 ∧ ‖g w‖ ≤ 2 * C * ((level n)⁻¹ ^ k) := by
    filter_upwards [flow_time m p t] with w hw
    exact discounted_bound n d hk hτ (withTime F (X.view i w)) hw.1
      (hb _ (Icc_subset_Icc_right ht.2 hw) w.2 i)
  have hi : Integrable g (flow m p t) :=
    Integrable.of_bound hm.aestronglyMeasurable (2 * C * ((level n)⁻¹ ^ k)) (hu.mono fun _ h' => h'.2)
  have ha : τ = 0 ∨ 0 < τ := hτ.1.eq_or_lt.imp_left Eq.symm
  apply sub_nonpos.mp
  have htest := h.pairedOn (g := g) ht ha i e ((momentTest_smooth n k C).comp
    (withTime F).contDiff)
    (fun _ hs z => momentTest_bound n hk hc hs.1 (F z))
    ((momentVector_smooth n k C).comp (withTime F).contDiff)
    (fun _ hs z => momentVector_bound n hk hc hs.1 (F z)) (hF.glued _ i)
    hi (hF.cancellation n e b U τ i)
  exact htest.le.trans (integral_nonpos_of_ae (hu.mono fun _ h' => h'.1))

theorem phase_power_on (ht : t ∈ Icc 0 T) (i : ι)
    (hi : Integrable (fun y => phasePower k (F (X.site y i))) (laws m p 0)) :
    Integrable (fun y => phasePower k (F (X.site y i))) (laws m p t) ∧
    (∫ y, phasePower k (F (X.site y i)) ∂laws m p t) ≤
      Real.exp (momentRate d k M R * t) * ∫ y, phasePower k (F (X.site y i)) ∂laws m p 0 := by
  let C := momentRate d k M R
  let test := fun n y => capPower n k (phaseRadius (F (X.site y i)))
  have hf n s (hs : s ∈ Icc 0 T) : Integrable (test n) (laws m p s) := by
    haveI : IsProbabilityMeasure (laws m p s) := (h.path.density s hs).probability
    refine Integrable.of_bound (((capPower_smooth n k phaseRadius_smooth phaseRadius_pos).continuous.comp
      (F.continuous.comp (X.read i).continuous)).aestronglyMeasurable) ((level n)⁻¹ ^ k) (ae_of_all _ fun y => ?_)
    change ‖capPower n k (phaseRadius (F (X.site y i)))‖ ≤ _
    rw [Real.norm_of_nonneg (capPower_pos n k (phaseRadius_pos _)).le]
    exact capPower_bound n hk (phaseRadius_pos _)
  refine fatou_bound (F := test) (fun n => hf n t ht)
    (fun n => ae_of_all _ fun y => (capPower_pos n k (phaseRadius_pos (F (X.site y i)))).le)
    ((phasePower_smooth k).continuous.comp (F.continuous.comp (X.read i).continuous)).measurable
    (ae_of_all _ fun y => capPower_limit k (phaseRadius_pos (F (X.site y i)))) (fun n => ?_)
  have hu := h.moment_test_on hF e hk hM hτ hb ht n i
  change (∫ y, Real.exp (-C*t) * test n y ∂laws m p t) ≤
    ∫ y, Real.exp (-C*0) * test n y ∂laws m p 0 at hu
  rw [integral_const_mul,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hu
  simp only [mul_zero,Real.exp_zero,one_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left
    (integral_mono (hf n 0 (left_mem_Icc.mpr (ht.1.trans ht.2))) hi
      (fun y => capPower_le n hk (phaseRadius_pos _))) (Real.exp_pos _).le)

end Projected

variable
  (h : KineticLaw X m p b U τ T) (e : OrthonormalBasis (Fin d) ℝ V)
  (hk : 0 ≤ k) (hM : 0 ≤ M) (hτ : τ ∈ Icc 0 R)
  (hb : ∀ s ∈ Icc 0 T, ∀ y i, ‖b s y i‖ ≤ M)

include h e hk hM hτ hb

theorem moment_test (ht : t ∈ Icc 0 T) (n : ℕ) (i : ι) :
    pairing m p (momentTest n k (momentRate d k M R) ∘ X.view i) t ≤
      pairing m p (momentTest n k (momentRate d k M R) ∘ X.view i) 0 :=
  h.moment_test_on (.full X) e hk hM hτ hb ht n i

theorem phase_power (ht : t ∈ Icc 0 T) (i : ι)
    (hi : Integrable (fun y => phasePower k (X.site y i)) (laws m p 0)) :
    Integrable (fun y => phasePower k (X.site y i)) (laws m p t) ∧
    (∫ y, phasePower k (X.site y i) ∂laws m p t) ≤
      Real.exp (momentRate d k M R * t) * ∫ y, phasePower k (X.site y i) ∂laws m p 0 :=
  h.phase_power_on (.full X) e hk hM hτ hb ht i hi

end KineticLaw
end
end JabinWang.JFA
