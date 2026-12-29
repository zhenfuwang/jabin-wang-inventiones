import JabinWang.JFA.TorusExtension

/-!
# A velocity-only weight on the torus

Freeze the position in the weight obtained on the covering space.
Its change on one cell is bounded by the diameter times the Lipschitz
constant. This preserves the two exponential integrability properties.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

def freeze (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Phase V →L[ℝ] Phase V := (0 : Phase V →L[ℝ] V).prod (ContinuousLinearMap.snd ℝ V V)

variable {W : Phase V → ℝ} {L β : ℝ}

omit [BorelSpace V] in
theorem phase_le (C : TorusCell V) : C.phase dx dv ≤ dx.prod dv := by
  rw [C.phase_eq]
  exact Measure.restrict_le_self

omit [BorelSpace V] [FiniteDimensional ℝ V] [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] in
theorem freeze_error (hW : SmoothWeight (dx.prod dv) W L β) {z : Phase V} (hz : z ∈ C.strip) :
    |W (freeze V z) - W z| ≤ L * C.size := by
  have hb (x) : ‖fderiv ℝ W x‖ ≤ L :=
    ContinuousLinearMap.opNorm_le_bound _ hW.constant (hW.derivative x)
  have he := (convex_univ (𝕜 := ℝ) (E := Phase V)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hW.smooth.differentiable (by simp) x) (fun x _ => hb x)
    (mem_univ z) (mem_univ (freeze V z))
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hW.constant)
  change ‖((0:V),z.2) - z‖ ≤ _
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,zero_sub,sub_self,norm_zero,norm_neg]
  exact max_le (C.bounded (C.region_closed hz.1)).le C.size_pos.le

theorem freeze_weight (C : TorusCell V) (hW : SmoothWeight (dx.prod dv) W L β) :
    ∃ b, SmoothWeight (C.phase dx dv) (W ∘ freeze V) L b := by
  have hd := hW.smooth.comp (freeze V).contDiff
  have hi : Integrable (fun z => Real.exp (-(W ∘ freeze V) z)) (C.phase dx dv) := by
    refine ((hW.integrable.mono_measure C.phase_le).const_mul (Real.exp (L * C.size))).mono'
      hd.continuous.neg.rexp.aestronglyMeasurable ?_
    rw [C.phase_eq]
    filter_upwards [ae_restrict_mem C.strip_open.measurableSet] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,Real.exp_le_exp,
      Function.comp_apply]
    linarith [(abs_le.mp (freeze_error hW hz)).1]
  refine ⟨_,⟨hd.continuous.measurable,fun z => hW.nonneg _,hi,le_rfl⟩,hd,hW.constant,?_⟩
  intro z v
  rw [((hW.smooth.differentiable (by simp) _).hasFDerivAt.comp z
    (freeze V).hasFDerivAt).fderiv]
  refine (hW.derivative _ _).trans (mul_le_mul_of_nonneg_left ?_ hW.constant)
  change ‖((0:V),v.2)‖ ≤ ‖v‖
  rw [Prod.norm_def,norm_zero]
  exact max_le (norm_nonneg _) (by rw [Prod.norm_def]; exact le_max_right _ _)

private theorem compare_excess {a u x y R : ℝ} (ha : 1 ≤ a) (hu : 0 ≤ u) (hR : 0 ≤ R)
    (he : |y-x| ≤ R) :
    max (Real.log (a*u) + y) 0 ≤ (Real.log a + R) + max (Real.log u + x) 0 := by
  have h := Real.log_nonneg ha
  refine max_le ?_ (add_nonneg (add_nonneg h hR) (le_max_right _ _))
  refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
  rcases hu.eq_or_lt with hu|hu
  · rw [← hu,mul_zero]
    linarith [(abs_le.mp he).2]
  rw [Real.log_mul (zero_lt_one.trans_le ha).ne' hu.ne']
  linarith [(abs_le.mp he).2]

theorem freeze_excess {p f : Phase V → ℝ} {a : ℝ}
    (hp : Density (dx.prod dv) p) (hf : Density (C.phase dx dv) f)
    (ha : 1 ≤ a) (he : ∀ z ∈ C.strip, f z = a * p z)
    (hW : SmoothWeight (dx.prod dv) W L β)
    (hx : ExponentialBound (lawOfDensity (dx.prod dv) p) (excess p W) δ θ) :
    ∃ b, ExponentialBound (lawOfDensity (C.phase dx dv) f) (excess f (W ∘ freeze V)) δ b := by
  let H := Real.log a + L * C.size
  have hm : Measurable (excess f (W ∘ freeze V)) :=
    (hf.measurable.log.add (hW.measurable.comp (freeze V).continuous.measurable)).max measurable_const
  refine ⟨_,hx.positive,hm,fun _ => le_max_right _ _,?_,le_rfl⟩
  rw [hf.weighted]
  have hi := ((hp.weighted _).mp hx.integrable).mono_measure (C.phase_le (dx := dx) (dv := dv))
  refine (hi.const_mul (a * Real.exp (δ*H))).mono'
    (hf.measurable.mul (measurable_const.mul hm).exp).aestronglyMeasurable ?_
  rw [C.phase_eq]
  filter_upwards [ae_restrict_mem C.strip_open.measurableSet] with z hz
  have hb : excess f (W ∘ freeze V) z ≤ H + excess p W z := by
    unfold excess
    rw [he z hz]
    exact compare_excess ha (hp.nonneg _) (mul_nonneg hW.constant C.size_pos.le) (freeze_error hW hz)
  rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg _) (Real.exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hb hx.positive.le)) (hf.nonneg _)).trans_eq ?_
  rw [mul_add,Real.exp_add,he z hz]
  ring

theorem Strong.weight (h : C.Strong dx dv K e q X S σ T δ θ) :
    ∃ W L β δ θ, SmoothWeight (C.phase dx dv) (W ∘ freeze V) L β ∧
      ExponentialBound (laws (C.phase dx dv) q 0) (excess (q 0) (W ∘ freeze V)) δ θ := by
  obtain ⟨p,a,hp,ha,he,W,L,β,δ',θ',hw,hx⟩ := h.extension
  obtain ⟨b,hb⟩ := C.freeze_weight hw
  obtain ⟨c,hc⟩ := freeze_excess hp (h.path.density 0 (left_mem_Icc.mpr h.positive.le)) ha he hw hx
  exact ⟨W,L,b,δ',c,hb,hc⟩

end
end JabinWang.JFA.TorusCell
