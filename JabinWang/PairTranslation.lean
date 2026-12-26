import JabinWang.RegularizedRows

/-!
# Simultaneous translation of two coordinates

A displacement does not change under a simultaneous translation. Testing
the joint score in this direction moves the derivative of a one-particle
weight onto the two scores without differentiating the pair potential.
The same identity holds for the product of two independent laws.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

variable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The score of one observed position, expressed in coordinates. -/
def SpatialScore (μ : Measure Ω) (X : Ω → Cell d) (u : Fin d → Ω → ℝ) : Prop :=
  ∀ j g, PeriodicTest g → (∫ z, cellPartial j g (X z) ∂μ) = -(∫ z, u j z * g (X z) ∂μ)

/-- Translation of a pair preserves its displacement. -/
def PairTranslation (μ : Measure Ω) (X Y : Ω → Cell d) (u v : Fin d → Ω → ℝ) : Prop :=
  ∀ j g ψ, PeriodicTest g → PeriodicTest ψ →
    (∫ z, cellPartial j g (X z) * ψ (X z - Y z) ∂μ) =
      -(∫ z, u j z * (g (X z) * ψ (X z - Y z)) ∂μ) -
       (∫ z, v j z * (g (X z) * ψ (X z - Y z)) ∂μ)

theorem PeriodicTest.memLp_comp {g : Cell d → ℝ} (hg : PeriodicTest g)
    (μ : Measure Ω) {X : Ω → Cell d} (hX : Measurable X) :
    MemLp (fun z => g (X z)) ⊤ μ := by
  obtain ⟨C, hC⟩ := hg.bounded
  exact memLp_top_of_bound (hg.1.continuous.measurable.comp hX).aestronglyMeasurable C
    (ae_of_all _ fun z => hC _)

section Joint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure (ℝ × (Fin N → Cell d))} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E}

theorem JointScore.spatial (hw : JointScore μ w e) (i : Fin N) :
    SpatialScore μ (fun z => z.2 i) (fun j z => ⟪w i z, e j⟫) := by
  intro j g hg
  have ht : JointPeriodicTest (fun x : Fin N → Cell d => g (x i)) :=
    joint_of_periodic (hg.1.comp (contDiff_apply ℝ (Cell d) i)) fun b x => hg.2 (b i) (x i)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (hw i j _ ht)
  have hd := (hg.1.differentiable (by simp) (z.2 i)).hasFDerivAt.comp z.2
    (hasFDerivAt_apply (𝕜 := ℝ) i z.2)
  rw [show fderiv ℝ (fun y : Fin N → Cell d => g (y i)) z.2 = _ from hd.fderiv]
  simp [cellPartial]

private theorem diagonal_test (i l : Fin N) {g ψ : Cell d → ℝ}
    (hg : PeriodicTest g) (hψ : PeriodicTest ψ) :
    JointPeriodicTest (fun x : Fin N → Cell d => g (x i) * ψ (x i - x l)) := by
  refine joint_of_periodic ((hg.1.comp (contDiff_apply ℝ (Cell d) i)).mul
    (hψ.1.comp ((contDiff_apply ℝ (Cell d) i).sub (contDiff_apply ℝ (Cell d) l)))) ?_
  intro a x
  have he : (x i + fun j => (a i j : ℝ)) - (x l + fun j => (a l j : ℝ)) =
      (x i - x l) + fun j => ((a i j - a l j : ℤ) : ℝ) := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    ring
  simp only [Pi.add_apply, hg.2 (a i) (x i), he, hψ.2 (fun j => a i j - a l j) (x i - x l)]

private theorem diagonal_partial {i l : Fin N} (hil : i ≠ l) (j : Fin d)
    {g ψ : Cell d → ℝ} (hg : PeriodicTest g) (hψ : PeriodicTest ψ) (x : Fin N → Cell d) :
    let f := fun y : Fin N → Cell d => g (y i) * ψ (y i - y l)
    jointPartial i j f x + jointPartial l j f x =
      cellPartial j g (x i) * ψ (x i - x l) := by
  intro f
  have hi := hasFDerivAt_apply (𝕜 := ℝ) i x
  have hl := hasFDerivAt_apply (𝕜 := ℝ) l x
  have hh := ((hg.1.differentiable (by simp) (x i)).hasFDerivAt.comp x hi).mul
    ((hψ.1.differentiable (by simp) (x i - x l)).hasFDerivAt.comp x (hi.sub hl))
  unfold jointPartial
  rw [← map_add, show fderiv ℝ f x = _ from hh.fderiv]
  simp [hil, hil.symm, cellPartial, mul_comm]

/-- For distinct particles we may test along the sum of their coordinate
directions. The derivative of the relative-position test cancels exactly. -/
theorem JointScore.pairTranslation [IsFiniteMeasure μ] (hw : JointScore μ w e)
    {i l : Fin N} (hil : i ≠ l) :
    PairTranslation μ (fun z => z.2 i) (fun z => z.2 l)
      (fun j z => ⟪w i z, e j⟫) (fun j z => ⟪w l z, e j⟫) := by
  intro j g ψ hg hψ
  have ht := diagonal_test i l hg hψ
  have hi := (joint_memLp_top (μ := μ) (partial_joint ht i j)).integrable le_top
  have hl := (joint_memLp_top (μ := μ) (partial_joint ht l j)).integrable le_top
  rw [sub_eq_add_neg, ← hw i j _ ht, ← hw l j _ ht]
  refine Eq.trans ?_ (integral_add hi hl)
  exact integral_congr_ae (ae_of_all _ fun z => (diagonal_partial hil j hg hψ z.2).symm)

end Joint

section Product

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Ω} {ν : Measure Λ}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {X : Ω → Cell d} {Y : Λ → Cell d}
  {u : Fin d → Ω → ℝ} {v : Fin d → Λ → ℝ}

private theorem first_translation (hu : SpatialScore μ X u) (hX : Measurable X)
    (j : Fin d) {g ψ : Cell d → ℝ} (hg : PeriodicTest g) (hψ : PeriodicTest ψ)
    (a : Cell d) :
    (∫ z, cellPartial j g (X z) * ψ (X z - a) ∂μ) +
    (∫ z, g (X z) * cellPartial j ψ (X z - a) ∂μ) =
      -(∫ z, u j z * (g (X z) * ψ (X z - a)) ∂μ) := by
  have h := hψ.shift (-a)
  have ht : PeriodicTest (fun x => g x * ψ (x + -a)) :=
    ⟨hg.1.mul h.1, fun b x => congrArg₂ (· * ·) (hg.2 b x) (h.2 b x)⟩
  have hi := (((hg.partial j).memLp_comp μ hX).integrable le_top).mul_of_top_left
    (h.memLp_comp μ hX)
  have hl := ((hg.memLp_comp μ hX).integrable le_top).mul_of_top_left
    ((hψ.partial j).memLp_comp μ (hX.add_const (-a)))
  simp only [sub_eq_add_neg]
  refine Eq.trans (integral_add hi hl).symm (Eq.trans ?_ (hu j _ ht))
  apply integral_congr_ae
  filter_upwards with z
  let f := fun x => ψ (x + -a)
  have he : fderiv ℝ f (X z) (Pi.single j 1) = cellPartial j ψ (X z + -a) :=
    congrFun (cellPartial_shift (φ := ψ) (-a) j) (X z)
  change _ = fderiv ℝ (g * f) (X z) (Pi.single j 1)
  rw [fderiv_mul (hg.1.differentiable (by simp) _) (h.1.differentiable (by simp) _),
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, he]
  simp only [cellPartial, smul_eq_mul, Pi.mul_apply]
  ring

omit [IsFiniteMeasure ν] in
private theorem second_translation (hv : SpatialScore ν Y v)
    (j : Fin d) {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) (a : Cell d) :
    (∫ z, cellPartial j ψ (a - Y z) ∂ν) = ∫ z, v j z * ψ (a - Y z) ∂ν := by
  let f := fun x => ψ (a - x)
  have ht : PeriodicTest f := by
    refine ⟨hψ.1.comp (contDiff_const.sub contDiff_id), fun b x => ?_⟩
    have h : a - (x + fun i => (b i : ℝ)) = (a - x) + fun i => ((-b i : ℤ) : ℝ) := by
      ext i
      simp [sub_eq_add_neg, add_assoc, add_comm]
    unfold f
    rw [h, hψ.2 (fun i => -b i)]
  have he (x) : cellPartial j f x = -cellPartial j ψ (a - x) := by
    have hd := (hψ.1.differentiable (by simp) (a - x)).hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) a x).sub (hasFDerivAt_id x))
    rw [cellPartial, show fderiv ℝ f x = _ from hd.fderiv]
    simp [cellPartial]
  have h := hv j _ ht
  simp_rw [he, integral_neg, neg_inj] at h
  exact h

/-- Tensorization of the translation identity. The two score laws may
live on different spaces. -/
theorem SpatialScore.pairTranslation (hu : SpatialScore μ X u) (hv : SpatialScore ν Y v)
    (hX : Measurable X) (hY : Measurable Y)
    (hi : ∀ j, Integrable (u j) μ) (hl : ∀ j, Integrable (v j) ν) :
    PairTranslation (μ.prod ν) (fun z => X z.1) (fun z => Y z.2)
      (fun j z => u j z.1) (fun j z => v j z.2) := by
  intro j g ψ hg hψ
  have h₁ : Measurable (fun z : Ω × Λ => X z.1) := hX.comp measurable_fst
  have h₂ : Measurable (fun z : Ω × Λ => Y z.2) := hY.comp measurable_snd
  have hδ := h₁.sub h₂
  have hgm := hg.memLp_comp (μ.prod ν) h₁
  have hψm := hψ.memLp_comp (μ.prod ν) hδ
  have ha : Integrable (fun z => cellPartial j g (X z.1) * ψ (X z.1 - Y z.2)) (μ.prod ν) :=
    (((hg.partial j).memLp_comp (μ.prod ν) h₁).integrable le_top).mul_of_top_left hψm
  have hb : Integrable (fun z => g (X z.1) * cellPartial j ψ (X z.1 - Y z.2)) (μ.prod ν) :=
    (hgm.integrable le_top).mul_of_top_left ((hψ.partial j).memLp_comp (μ.prod ν) hδ)
  have hc : Integrable (fun z => u j z.1 * (g (X z.1) * ψ (X z.1 - Y z.2))) (μ.prod ν) :=
    ((hi j).comp_fst ν).mul_of_top_left (hψm.mul' hgm)
  have hd : Integrable (fun z => v j z.2 * (g (X z.1) * ψ (X z.1 - Y z.2))) (μ.prod ν) :=
    ((hl j).comp_snd μ).mul_of_top_left (hψm.mul' hgm)
  have he : (∫ z, cellPartial j g (X z.1) * ψ (X z.1 - Y z.2) ∂μ.prod ν) +
      (∫ z, g (X z.1) * cellPartial j ψ (X z.1 - Y z.2) ∂μ.prod ν) =
      -(∫ z, u j z.1 * (g (X z.1) * ψ (X z.1 - Y z.2)) ∂μ.prod ν) := by
    rw [integral_prod_symm _ ha, integral_prod_symm _ hb, integral_prod_symm _ hc,
      ← integral_add ha.integral_prod_right hb.integral_prod_right, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y => first_translation hu hX j hg hψ (Y y))
  have he' : (∫ z, g (X z.1) * cellPartial j ψ (X z.1 - Y z.2) ∂μ.prod ν) =
      ∫ z, v j z.2 * (g (X z.1) * ψ (X z.1 - Y z.2)) ∂μ.prod ν := by
    rw [integral_prod _ hb, integral_prod _ hd]
    apply integral_congr_ae
    filter_upwards with x
    simp only [integral_const_mul, second_translation hv j hψ, mul_left_comm (v j _) (g (X x)),
      integral_const_mul]
  rw [he'] at he
  exact eq_sub_of_add_eq he

end Product
end JabinWang
