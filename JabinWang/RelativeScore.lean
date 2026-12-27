import JabinWang.WeightedTests
import JabinWang.ParticleSlice
import JabinWang.PeriodicCalculus

/-!
# Score tests for relative particle positions

For two distinct particles, differentiating a test of their relative
position in the first particle gives its ordinary spatial derivative.
This also applies with a component of a smooth test gradient as a weight.
-/

namespace JabinWang
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {N d : ℕ}

/-- Integration by parts in the relative position of two particles,
with scalar weights on the derivative and on the test function. -/
def RelativeCoordinate (μ : Measure (ℝ × (Fin N → Cell d))) (i l : Fin N) (j : Fin d)
    (b H : ℝ × (Fin N → Cell d) → ℝ) : Prop :=
  ∀ ψ, PeriodicTest ψ →
    (∫ z, b z * cellPartial j ψ (z.2 i - z.2 l) ∂μ) =
      -(∫ z, H z * ψ (z.2 i - z.2 l) ∂μ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure (ℝ × (Fin N → Cell d))} {u : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E}

private theorem relative_test (i l : Fin N) {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) :
    JointPeriodicTest (fun x : Fin N → Cell d => ψ (x i - x l)) := by
  refine joint_of_periodic (hψ.1.comp
    ((contDiff_apply ℝ (Cell d) i).sub (contDiff_apply ℝ (Cell d) l))) ?_
  intro a x
  have he : (x i + fun j => (a i j : ℝ)) - (x l + fun j => (a l j : ℝ)) =
      (x i - x l) + fun j => ((a i j - a l j : ℤ) : ℝ) := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    ring
  simp only [Pi.add_apply, he]
  exact hψ.2 (fun j => a i j - a l j) (x i - x l)

private theorem relative_partial {i l : Fin N} (hil : i ≠ l) (j : Fin d)
    {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) (x : Fin N → Cell d) :
    jointPartial i j (fun y => ψ (y i - y l)) x = cellPartial j ψ (x i - x l) := by
  have hf := ((hψ.1.differentiable (by simp) (x i - x l)).hasFDerivAt.comp x
    ((hasFDerivAt_apply (𝕜 := ℝ) i x).sub (hasFDerivAt_apply (𝕜 := ℝ) l x))).fderiv
  unfold jointPartial cellPartial
  rw [show fderiv ℝ (fun y : Fin N → Cell d => ψ (y i - y l)) x = _ from hf]
  simp [hil.symm]

/-- A joint score gives the score identity against tests of any
off-diagonal relative position. -/
theorem JointScore.relative (h : JointScore μ u e) (i l : Fin N) (hil : i ≠ l) (j : Fin d) :
    RelativeCoordinate μ i l j (fun _ => 1) (fun z => ⟪u i z, e j⟫) := by
  intro ψ hψ
  refine Eq.trans ?_ (h i j _ (relative_test i l hψ))
  apply integral_congr_ae
  filter_upwards with z
  rw [one_mul]
  exact (relative_partial hil j hψ z.2).symm

/-- Weight a relative-coordinate test by a smooth function of the full configuration. -/
theorem JointScore.relative_product [IsFiniteMeasure μ] (h : JointScore μ u e)
    {i l : Fin N} (hil : i ≠ l) (j : Fin d) (hu : MemLp (u i) 2 μ)
    {g : (Fin N → Cell d) → ℝ} (hg : JointPeriodicTest g) :
    RelativeCoordinate μ i l j (fun z => g z.2)
      (fun z => ⟪u i z, e j⟫ * g z.2 + jointPartial i j g z.2) := by
  intro ψ hψ
  let f := fun x : Fin N → Cell d => ψ (x i - x l)
  have hf : JointPeriodicTest f := relative_test i l hψ
  have hgf : JointPeriodicTest (g * f) := joint_of_periodic (hg.1.mul hf.1)
    fun a x => congrArg₂ (· * ·) (hg.2.1 a x) (hf.2.1 a x)
  have hiff :
      (∫ z, g z.2 * cellPartial j ψ (z.2 i - z.2 l) + jointPartial i j g z.2 * f z.2 ∂μ) =
        -(∫ z, ⟪u i z, e j⟫ * (g z.2 * f z.2) ∂μ) := by
    refine Eq.trans ?_ (h i j _ hgf)
    apply integral_congr_ae
    filter_upwards with z
    have he : fderiv ℝ f z.2 (Pi.single i (Pi.single j 1)) =
        cellPartial j ψ (z.2 i - z.2 l) := relative_partial hil j hψ z.2
    rw [fderiv_mul (hg.1.differentiable (by simp) _) (hf.1.differentiable (by simp) _),
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, he]
    simp only [jointPartial, smul_eq_mul]
    ring
  have h1 : Integrable (fun z => g z.2 * cellPartial j ψ (z.2 i - z.2 l)) μ :=
    ((joint_memLp_top hg).integrable le_top).mul_of_top_left
      (joint_memLp_top (relative_test i l (hψ.partial j)))
  have h2 : Integrable (fun z => jointPartial i j g z.2 * f z.2) μ :=
    ((joint_memLp_top (partial_joint hg i j)).integrable le_top).mul_of_top_left
      (joint_memLp_top hf)
  have h3 : Integrable (fun z => ⟪u i z, e j⟫ * (g z.2 * f z.2)) μ :=
    ((hu.integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)).mul_of_top_left
      (joint_memLp_top hgf)
  rw [integral_add h1 h2] at hiff
  change _ = -(∫ z, (⟪u i z, e j⟫ * g z.2 + jointPartial i j g z.2) * f z.2 ∂μ)
  simp only [add_mul, mul_assoc]
  rw [integral_add h3 h2]
  linarith only [hiff]

private theorem gradient_on_slice (he : Orthonormal ℝ e)
    {q : ℝ} (hq : ∀ᵐ z ∂μ, z.1 = q)
    {T : TestData (Fin N → Cell d) E N}
    (hT : (∃ φ, JointPeriodicTest φ ∧ T = configurationTest e φ) ∨
      (torusTests N e).admissible T) :
    ∃ g : Fin N → Fin d → (Fin N → Cell d) → ℝ,
      (∀ i j, JointPeriodicTest (g i j)) ∧
      ∀ᵐ z ∂μ, (∀ i, T.grad i z = ∑ j, g i j z.2 • e j) ∧
        ∀ i k, (torusTests N e).hessian T i k z = jointPartial i (finProdFinEquiv.symm k).2
          (g i (finProdFinEquiv.symm k).1) z.2 := by
  rcases hT with ⟨φ, hφ, rfl⟩ | ⟨f, hd, hp, rfl⟩
  · exact ⟨fun i j => jointPartial i j φ, partial_joint hφ,
      ae_of_all _ fun z => ⟨fun _ => rfl, fun i k => configuration_hessian he hφ i k z⟩⟩
  · refine ⟨fun i j x => spacePartial j f (q, x i),
      fun i j => joint_fixed_time q i (smooth_partial hd j) (hp.partial j), ?_⟩
    filter_upwards [hq] with z hz
    constructor
    · intro i
      simp only [ParticleTest.lift, classicalTest, Function.comp_apply, timePosition, hz]
    · intro i k
      rw [torusTests_hessian he]
      simp only [classicalTest, Function.comp_apply, timePosition, hz]
      exact (joint_fixed_time_partial q i _ (smooth_partial hd _) z.2).symm

/-- Both families of particle tests give the same weighted relative
coordinate identities on a single time slice. -/
theorem JointScore.relativeTests [IsFiniteMeasure μ] (h : JointScore μ u e)
    (hu : ∀ i, MemLp (u i) 2 μ) (he : Orthonormal ℝ e)
    {q : ℝ} (hq : ∀ᵐ z ∂μ, z.1 = q)
    {T : TestData (Fin N → Cell d) E N}
    (hT : (∃ φ, JointPeriodicTest φ ∧ T = configurationTest e φ) ∨
      (torusTests N e).admissible T) :
    (∀ i, MemLp (T.grad i) ⊤ μ) ∧
    (∀ i k, Integrable (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k) μ) ∧
    ∀ i l, i ≠ l → ∀ k, RelativeCoordinate μ i l (finProdFinEquiv.symm k).2
      (fun z => ⟪T.grad i z, e (finProdFinEquiv.symm k).1⟫)
      (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k) := by
  obtain ⟨g, hg, heq⟩ := gradient_on_slice he hq hT
  have hgrad (i j) : ∀ᵐ z ∂μ, ⟪T.grad i z, e j⟫ = g i j z.2 := by
    filter_upwards [heq] with z hz
    simp [hz.1 i, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he]
  have hderiv (i k) :
      weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k =ᵐ[μ] fun z =>
        ⟪u i z, e (finProdFinEquiv.symm k).2⟫ * g i (finProdFinEquiv.symm k).1 z.2 +
        jointPartial i (finProdFinEquiv.symm k).2 (g i (finProdFinEquiv.symm k).1) z.2 := by
    filter_upwards [heq, hgrad i (finProdFinEquiv.symm k).1] with z hz hg'
    simp only [weightedTestDerivative, hg', hz.2 i k]
  refine ⟨fun i => ?_, fun i k => ?_, fun i l hil k ψ hψ => ?_⟩
  · refine (sum_memLp_top (μ := μ) (e := e) (g := fun j z => g i j z.2)
      (fun j => joint_memLp_top (hg i j))).ae_eq ?_
    exact heq.mono fun z hz => (hz.1 i).symm
  · refine Integrable.congr ?_ (hderiv i k).symm
    have ha := ((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ)
      (e (finProdFinEquiv.symm k).2)
    exact (ha.mul_of_top_left (joint_memLp_top (hg i _))).add
      ((joint_memLp_top (partial_joint (hg i _) i _)).integrable le_top)
  · have hrel := h.relative_product hil (finProdFinEquiv.symm k).2 (hu i)
      (hg i (finProdFinEquiv.symm k).1) ψ hψ
    refine Eq.trans (integral_congr_ae ?_) (hrel.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [hgrad i (finProdFinEquiv.symm k).1] with z hz
      rw [hz]
    · filter_upwards [hderiv i k] with z hz
      rw [hz]

end JabinWang
