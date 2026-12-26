import JabinWang.SingularEntropySolution
import JabinWang.WeightedConvolution

/-!
# Score testing with a gradient weight

A product test transfers the coordinate score identity to each component
of a test gradient. The resulting derivative includes both the score
times the gradient and the corresponding Hessian entry. The two test
families use the same integral argument.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The particle score tested against all smooth periodic functions of
the configuration, with differentiation in one spatial coordinate. -/
def JointScore (μ : Measure (ℝ × (Fin N → Cell d)))
    (u : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) : Prop :=
  ∀ (i : Fin N) (j : Fin d) φ, JointPeriodicTest φ →
    (∫ z, fderiv ℝ φ z.2 (Pi.single i (Pi.single j 1)) ∂μ) =
      -(∫ z, ⟪u i z, e j⟫ * φ z.2 ∂μ)

variable {μ : Measure (ℝ × (Fin N → Cell d))}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}

theorem smooth_partial {f : ℝ × Cell d → ℝ}
    (h : ContDiff ℝ ∞ f) (j : Fin d) : ContDiff ℝ ∞ (spacePartial j f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem sum_memLp_top {g : Fin d → ℝ × (Fin N → Cell d) → ℝ}
    (hg : ∀ j, MemLp (g j) ⊤ μ) :
    MemLp (fun z => ∑ j, g j z • e j) ⊤ μ :=
  memLp_finset_sum Finset.univ (f := fun j z => g j z • e j)
    fun j _ => (memLp_top_const (e j)).smul (hg j)

/-- Collect the product-rule terms using the boundedness of the two tests. -/
private theorem weighted_product [IsFiniteMeasure μ] {i : Fin N} {j : Fin d}
    {a b D : ℝ × (Fin N → Cell d) → ℝ}
    (ha : Integrable a μ) (hb : MemLp b ⊤ μ) (hD : Integrable D μ)
    (hbound : ∀ ψ, ContDiff ℝ ∞ ψ → SpacePeriodic ψ →
      MemLp (fun z => ψ (timePosition i z)) ⊤ μ)
    (hprod : ∀ ψ, ContDiff ℝ ∞ ψ → SpacePeriodic ψ →
      (∫ z, b z * spacePartial j ψ (timePosition i z) + D z * ψ (timePosition i z) ∂μ) =
        -(∫ z, a z * (b z * ψ (timePosition i z)) ∂μ)) :
    Integrable (fun z => a z * b z + D z) μ ∧
    WeightedCoordinate μ i j b (fun z => a z * b z + D z) := by
  have hab : Integrable (fun z => a z * b z) μ := ha.mul_of_top_left hb
  refine ⟨hab.add hD, fun ψ hd hp => ?_⟩
  have hψ := hbound ψ hd hp
  have hψ' := hbound _ (smooth_partial hd j) (hp.partial j)
  have h := hprod ψ hd hp
  have h1 : Integrable (fun z => b z * spacePartial j ψ (timePosition i z)) μ :=
    (hb.integrable le_top).mul_of_top_left hψ'
  have h2 : Integrable (fun z => D z * ψ (timePosition i z)) μ := hD.mul_of_top_left hψ
  rw [integral_add h1 h2] at h
  simp only [add_mul, mul_assoc]
  have he : Integrable (fun z => a z * (b z * ψ (timePosition i z))) μ := by
    simp_rw [← mul_assoc]
    exact hab.mul_of_top_left hψ
  rw [integral_add he h2]
  linarith only [h]

/-- Weighted testing on sums of one-particle space-time functions.
Only the time coordinate needs a support bound. -/
theorem CoordinateScore.weightedTests [IsFiniteMeasure μ] (h : CoordinateScore μ u e)
    (hu : ∀ i, MemLp (u i) 2 μ) (he : Orthonormal ℝ e)
    {t : ℝ} (ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t)
    {T : TestData (Fin N → Cell d) E N} (hT : (torusTests N e).admissible T) :
    (∀ i, MemLp (T.grad i) ⊤ μ) ∧
    (∀ i k, Integrable (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k) μ) ∧
    ∀ i k, WeightedCoordinate μ i (finProdFinEquiv.symm k).2
      (fun z => ⟪T.grad i z, e (finProdFinEquiv.symm k).1⟫)
      (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k) := by
  obtain ⟨f, hd, hp, rfl⟩ := hT
  have hbound (i : Fin N) (ψ) (hψ : ContDiff ℝ ∞ ψ) (hper : SpacePeriodic ψ) :
      MemLp (fun z => ψ (timePosition i z)) ⊤ μ := by
    obtain ⟨C, hC⟩ := hper.boundedOn hψ.continuous t
    have hm : Measurable (timePosition (X := Cell d) i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact memLp_top_of_bound (hψ.continuous.measurable.comp hm).aestronglyMeasurable C
      (ht.mono fun z hz => hC _ hz)
  have hpair (i : Fin N) (l j : Fin d) :=
    weighted_product (j := j) (((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j))
      (hbound i _ (smooth_partial hd l) (hp.partial l))
      ((hbound i _ (smooth_partial (smooth_partial hd l) j)
        ((hp.partial l).partial j)).integrable le_top) (hbound i) (by
        intro ψ hψ hper
        have hp' : SpacePeriodic (fun x => spacePartial l f x * ψ x) :=
          fun b x => congrArg₂ (· * ·) (hp.partial l b x) (hper b x)
        refine Eq.trans ?_ (h i j (spacePartial l f * ψ) ((smooth_partial hd l).mul hψ) hp')
        apply integral_congr_ae
        filter_upwards with z
        simp only [spacePartial, fderiv_mul ((smooth_partial hd l).differentiable (by simp) _)
          (hψ.differentiable (by simp) _), ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring)
  refine ⟨fun i => sum_memLp_top (g := fun j z => spacePartial j f (timePosition i z))
    (fun j => hbound i _ (smooth_partial hd j) (hp.partial j)), ?_⟩
  unfold weightedTestDerivative
  simp only [torusTests_hessian he]
  simp [ParticleTest.lift, classicalTest, sum_inner, real_inner_smul_left,
    orthonormal_iff_ite.mp he]
  exact ⟨fun i k => (hpair i _ _).1, fun i k => (hpair i _ _).2⟩

theorem joint_of_periodic {φ : (Fin N → Cell d) → ℝ}
    (hd : ContDiff ℝ ∞ φ)
    (hp : ∀ a : Fin N → Fin d → ℤ, Function.Periodic φ (fun i j => (a i j : ℝ))) :
    JointPeriodicTest φ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin N → Cell d)) (b := 1))
    |>.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨hd, hp, C, fun x => ?_⟩
  have hx : fracCoords x ∈ Icc (0 : Fin N → Cell d) 1 :=
    ⟨fun _ _ => Int.fract_nonneg _, fun _ _ => (Int.fract_lt_one _).le⟩
  have he : fracCoords x + (fun i j => (⌊x i j⌋ : ℝ)) = x := by
    ext i j
    simp only [fracCoords, Pi.add_apply, Int.fract, sub_add_cancel]
  have hper := hp (fun i j => ⌊x i j⌋) (fracCoords x)
  rw [he] at hper
  rw [hper, ← Real.norm_eq_abs]
  exact hC _ hx

/-- Spatial derivative in a single coordinate of one particle. -/
noncomputable def jointPartial (i : Fin N) (j : Fin d)
    (φ : (Fin N → Cell d) → ℝ) (x : Fin N → Cell d) : ℝ :=
  fderiv ℝ φ x (Pi.single i (Pi.single j 1))

theorem partial_joint {φ : (Fin N → Cell d) → ℝ} (hφ : JointPeriodicTest φ)
    (i : Fin N) (j : Fin d) : JointPeriodicTest (jointPartial i j φ) := by
  refine joint_of_periodic ((hφ.1.fderiv_right (by simp)).clm_apply contDiff_const) ?_
  intro a x
  unfold jointPartial
  rw [← fderiv_comp_add_right, show (fun y => φ (y + fun k l => (a k l : ℝ))) = φ
    from funext (hφ.2.1 a)]

theorem joint_memLp_top {φ : (Fin N → Cell d) → ℝ} (hφ : JointPeriodicTest φ) :
    MemLp (fun z => φ z.2) ⊤ μ := by
  obtain ⟨C, hC⟩ := hφ.2.2
  exact memLp_top_of_bound (hφ.1.continuous.comp continuous_snd).aestronglyMeasurable C
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hC z.2))

theorem joint_fixed_time (q : ℝ) (i : Fin N) {ψ : ℝ × Cell d → ℝ}
    (hd : ContDiff ℝ ∞ ψ) (hp : SpacePeriodic ψ) :
    JointPeriodicTest (fun x : Fin N → Cell d => ψ (q, x i)) := by
  refine joint_of_periodic (hd.comp (contDiff_const.prodMk (contDiff_apply ℝ (Cell d) i))) ?_
  intro a x
  simpa using hp (a i) (q, x i)

theorem joint_fixed_time_partial (q : ℝ) (i : Fin N) (j : Fin d)
    {ψ : ℝ × Cell d → ℝ} (hd : ContDiff ℝ ∞ ψ) (x : Fin N → Cell d) :
    jointPartial i j (fun y : Fin N → Cell d => ψ (q, y i)) x = spacePartial j ψ (q, x i) := by
  have hf := ((hd.differentiable (by simp) (q, x i)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) q x).prodMk (hasFDerivAt_apply (𝕜 := ℝ) i x))).fderiv
  unfold jointPartial spacePartial
  rw [show fderiv ℝ (fun y : Fin N → Cell d => ψ (q, y i)) x = _ from hf]
  simp [spaceAxis]

private theorem partial_update {g : (Fin N → Cell d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) :
    spacePartial j (fun w => g (Function.update z.2 i w.2)) (timePosition i z) =
      jointPartial i j g z.2 := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin N => Cell d) i
  have he : (fun w : ℝ × Cell d => Function.update z.2 i w.2) =
      fun w => Function.update z.2 i 0 + L w.2 := by
    funext w a
    by_cases ha : a = i
    · subst a
      simp [L]
    · simp [L, ha]
  have hL : HasFDerivAt (fun w : ℝ × Cell d => Function.update z.2 i w.2)
      (L.comp (ContinuousLinearMap.snd ℝ ℝ (Cell d))) (timePosition i z) := by
    rw [he]
    exact (L.hasFDerivAt.comp _ hasFDerivAt_snd).const_add _
  have hf := ((hg.differentiable (by simp) (Function.update z.2 i (timePosition i z).2))
    |>.hasFDerivAt.comp (timePosition i z) hL).fderiv
  unfold spacePartial jointPartial
  rw [show fderiv ℝ (fun w : ℝ × Cell d => g (Function.update z.2 i w.2))
    (timePosition i z) = _ from hf]
  simp [timePosition, L, spaceAxis]

theorem configuration_hessian (he : Orthonormal ℝ e)
    {φ : (Fin N → Cell d) → ℝ} (hφ : JointPeriodicTest φ) (i : Fin N) (k : Fin (d * d))
    (z : ℝ × (Fin N → Cell d)) :
    (torusTests N e).hessian (configurationTest e φ) i k z =
      jointPartial i (finProdFinEquiv.symm k).2
        (jointPartial i (finProdFinEquiv.symm k).1 φ) z.2 := by
  have h := partial_update (partial_joint hφ i (finProdFinEquiv.symm k).1).1 i
    (finProdFinEquiv.symm k).2 z
  simpa [torusTests, configurationTest, sum_inner, real_inner_smul_left,
    orthonormal_iff_ite.mp he, jointPartial] using h

/-- On a time slice, joint score testing suffices for all the weighted
identities of a smooth periodic configuration test. -/
theorem JointScore.weightedTests [IsFiniteMeasure μ] (h : JointScore μ u e)
    (hu : ∀ i, MemLp (u i) 2 μ) (he : Orthonormal ℝ e)
    {q : ℝ} (hq : ∀ᵐ z ∂μ, z.1 = q) {φ} (hφ : JointPeriodicTest φ) :
    let T := configurationTest e φ
    (∀ i, MemLp (T.grad i) ⊤ μ) ∧
    (∀ i k, Integrable (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k) μ) ∧
    ∀ i k, WeightedCoordinate μ i (finProdFinEquiv.symm k).2
      (fun z => ⟪T.grad i z, e (finProdFinEquiv.symm k).1⟫)
      (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k) := by
  have hbound (i : Fin N) (ψ) (hd : ContDiff ℝ ∞ ψ) (hp : SpacePeriodic ψ) :
      MemLp (fun z => ψ (timePosition i z)) ⊤ μ := by
    refine (joint_memLp_top (μ := μ) (joint_fixed_time q i hd hp)).ae_eq ?_
    filter_upwards [hq] with z hz
    simp [timePosition, hz]
  have hpair (i : Fin N) (l j : Fin d) :=
    weighted_product (j := j) (((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j))
      (joint_memLp_top (partial_joint hφ i l))
      ((joint_memLp_top (partial_joint (partial_joint hφ i l) i j)).integrable le_top)
      (hbound i) (by
        intro ψ hd hp
        let f := jointPartial i l φ
        let g := fun x : Fin N → Cell d => ψ (q, x i)
        have hf : JointPeriodicTest f := partial_joint hφ i l
        have hg : JointPeriodicTest g := joint_fixed_time q i hd hp
        have hfg : JointPeriodicTest (f * g) := joint_of_periodic (hf.1.mul hg.1)
          fun a x => congrArg₂ (· * ·) (hf.2.1 a x) (hg.2.1 a x)
        refine Eq.trans ?_ ((h i j _ hfg).trans ?_)
        · apply integral_congr_ae
          filter_upwards [hq] with z hz
          have hg' : fderiv ℝ g z.2 (Pi.single i (Pi.single j 1)) =
              spacePartial j ψ (q, z.2 i) := joint_fixed_time_partial q i j hd _
          rw [fderiv_mul (hf.1.differentiable (by simp) _) (hg.1.differentiable (by simp) _),
            ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.smul_apply, hg']
          simp only [timePosition, hz, f, g, jointPartial, smul_eq_mul]
          ring
        · apply congrArg Neg.neg
          apply integral_congr_ae
          filter_upwards [hq] with z hz
          simp [f, g, timePosition, hz])
  dsimp only
  refine ⟨fun i => sum_memLp_top (g := fun j z => jointPartial i j φ z.2)
    (fun j => joint_memLp_top (partial_joint hφ i j)), ?_⟩
  unfold weightedTestDerivative
  simp only [configuration_hessian he hφ]
  simp [configurationTest, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he]
  exact ⟨fun i k => (hpair i _ _).1, fun i k => (hpair i _ _).2⟩

end JabinWang
