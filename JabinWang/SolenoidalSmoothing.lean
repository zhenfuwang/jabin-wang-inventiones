import JabinWang.KernelAddition
import JabinWang.PeriodicDirection
import JabinWang.ExistenceProduct
import JabinWang.DivergenceSize

/-!
# Divergence-free regularizations in directions of constant density
-/

namespace JabinWang

open MeasureTheory Set Existence Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {N d : ℕ} {κ τ : KernelDistribution d} {ρ : ℝ → Config N d → ℝ}
  {p : Config N d → ℝ} {T s σ : ℝ} {φ : SpaceTime N d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {w : Fin N → SpaceTime N d → E}

theorem PeriodicTest.zero_of_square {D : Cell d → ℝ} (hD : PeriodicTest D)
    (hz : (∫ y, D y * D y ∂torusVolume d) = 0) (x : Cell d) : D x = 0 := by
  have ha : ∀ᵐ y ∂torusVolume d, D y = 0 := by
    have hv := (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg (D y))
      (hD.integrable_mul_right hD.integrable)).mp hz
    exact hv.mono fun _ h => mul_self_eq_zero.mp h
  have he := periodic_ae_of_cell (p := fun y => y = 0) hD.2 ha
  exact congrFun (Measure.eq_of_ae_eq he hD.1.continuous (continuous_const (y := (0:ℝ)))) x

/-- The regularized field has zero ordinary divergence everywhere,
including at the origin. -/
theorem DivergenceFreeKernel.regularized (hd : DivergenceFreeKernel τ)
    (hk : NegSobolev τ) (n : ℕ) (x : Cell d) :
    classicalDivergence (regularizedKernel τ n) x = 0 := by
  have hs := kernelSplit_chosen hk hd.div_mem
  have ht := hs.smooth_kernel n
  let D := classicalDivergence (regularizedKernel τ n)
  have hD : PeriodicTest D := classicalDivergence_test ht
  have hz : (∫ y, D y * D y ∂torusVolume d) = 0 := by
    rw [← (integrableKernel_of_smooth ht).divergence.action D hD, hs.smooth_divergence n () D hD]
    exact hd _ (hD.w11.test n)
  exact hD.zero_of_square hz x

/-- On each active component of the distribution the joint density
has zero weak derivative for every particle label. -/
def TangentToLaw (τ : KernelDistribution d) (p : Config N d → ℝ) : Prop :=
  ∀ j, (∀ ψ, PeriodicTest ψ → τ j ψ = 0) ∨ ∀ i, PeriodicFlow.FlatDirection p i j

theorem TangentToLaw.regularized (h : TangentToLaw τ p) (n : ℕ) (j : Fin d) :
    regularizedKernel τ n j = 0 ∨ ∀ i, PeriodicFlow.FlatDirection p i j := by
  refine (h j).imp_left (fun hz => ?_)
  funext x
  apply hz
  exact periodized_smooth
    ((smallBump (Cell d) n).contDiff_normed.comp (contDiff_const.sub contDiff_id))
    (((smallBump (Cell d) n).hasCompactSupport_normed (μ := volume)).comp_homeomorph
      (Homeomorph.subLeft x))

theorem PeriodicFlow.FlatDirection.parts {i : Fin N} {j : Fin d}
    (h : PeriodicFlow.FlatDirection p i j) (hi : Integrable p (base N d))
    {g v : Config N d → ℝ} (hg : JointPeriodicTest g) (hv : JointPeriodicTest v) :
    (∫ x, p x * (jointPartial i j g x * v x) ∂base N d) =
      -(∫ x, p x * (g x * jointPartial i j v x) ∂base N d) := by
  have he := h _ (hg.mul hv)
  have hr (x : Config N d) :
      jointPartial i j (fun y => g y * v y) x =
        g x * jointPartial i j v x + jointPartial i j g x * v x :=
    dx_mul (static hg) (static hv) i j (0,x)
  simp only [hr,mul_add] at he
  rw [integral_add ((hg.mul (partial_joint hv i j)).weighted hi)
    (((partial_joint hg i j).mul hv).weighted hi)] at he
  exact eq_neg_of_add_eq_zero_right he

/-- Before summing over the components, move one derivative to
the smooth interaction. Only the relative displacement is differentiated. -/
theorem TangentToLaw.transfer (h : TangentToLaw τ p) (hk : NegSobolev τ)
    (hd : DivergenceFreeKernel τ) (hi : Integrable p (base N d))
    {g : Config N d → ℝ} (hg : JointPeriodicTest g)
    {i l : Fin N} (hil : i ≠ l) (n : ℕ) (j : Fin d) :
    let k := regularizedKernel τ n j
    (∫ x, p x * (jointPartial i j g x * k (x i - x l)) ∂base N d) =
      -(∫ x, p x * (g x * cellPartial j k (x i - x l)) ∂base N d) := by
  intro k
  rcases h.regularized n j with hz | ha
  · simp [k, hz, cellPartial]
  have ht := (kernelSplit_chosen hk hd.div_mem).smooth_kernel n j
  have he (x) : jointPartial i j (fun y => k (y i - y l)) x = cellPartial j k (x i - x l) :=
    dx_relative hil j ht (0,x)
  simpa only [he] using (ha i).parts hi hg (v := fun y => k (y i - y l))
    ((moving_relative i l ht).slice 0)

/-- A single ordered pair gives zero after summing over coordinates.
Individual components of the derivative of the kernel may be nonzero. -/
theorem TangentToLaw.pair (h : TangentToLaw τ p) (hk : NegSobolev τ)
    (hd : DivergenceFreeKernel τ) (hi : Integrable p (base N d))
    {g : Config N d → ℝ} (hg : JointPeriodicTest g)
    {i l : Fin N} (hil : i ≠ l) (n : ℕ) :
    (∑ j, ∫ x, p x * (jointPartial i j g x * regularizedKernel τ n j (x i - x l))
      ∂base N d) = 0 := by
  have ht := (kernelSplit_chosen hk hd.div_mem).smooth_kernel n
  have hv (j : Fin d) (_ : j ∈ Finset.univ) := (hg.mul
    ((moving_relative i l ((ht j).partial j)).slice 0)).weighted hi
  simp only [h.transfer hk hd hi hg hil n, Finset.sum_neg_distrib]
  rw [← integral_finset_sum _ hv]
  have he (x : Config N d) : (∑ j, cellPartial j (regularizedKernel τ n j) (x i - x l)) = 0 :=
    hd.regularized hk n _
  simp only [← Finset.mul_sum,he,mul_zero,integral_zero,neg_zero]

end JabinWang
