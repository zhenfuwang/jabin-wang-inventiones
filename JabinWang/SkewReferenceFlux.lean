import JabinWang.SkewAverage
import JabinWang.SingularFlux

/-!
# Compact reference tests with a distributional divergence-free velocity
-/

namespace JabinWang

open MeasureTheory Filter Inviscid SingularFlow
open Set (Icc Ioc Ico Ioo)
open Finset
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {ψ : Cell d → ℝ}

/-- The sign follows from two integrations by parts. For a smooth
matrix the added velocity is the row divergence of the matrix. -/
def referenceRate (A : Potential d) (κ : KernelDistribution d) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ : ℝ) (ψ : Cell d → ℝ) (t : ℝ) :=
  SingularFlow.flux κ F r e 0 ψ t -
    ∑ j, ∫ x, A.flux σ (canonicalGrad r) t j x * cellPartial j ψ x ∂torusVolume d

open scoped ContDiff in
def ReferenceEquation (A : Potential d) (κ : KernelDistribution d) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ T : ℝ) : Prop :=
  ∀ φ : ℝ × Cell d → ℝ, ContDiff ℝ ∞ φ → SpacePeriodic φ → CompactTime T φ →
    (∫ s in (0 : ℝ)..T, ∫ x, r s x * deriv (fun t => φ (t,x)) s ∂torusVolume d) +
      (∫ x, r 0 x * φ (0,x) ∂torusVolume d) =
      -(∫ s in (0 : ℝ)..T, referenceRate A κ F r e σ (fun x => φ (s,x)) s)

def InteriorReference (A : Potential d) (κ : KernelDistribution d) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ T : ℝ) : Prop :=
  ∀ ψ, PeriodicTest ψ → InteriorBalance (cellObservation r ψ) (referenceRate A κ F r e σ ψ) T

theorem canonical_bound (hr : W1Reference r T c B C) (j : Fin d) :
    ∀ᵐ z ∂cellSlab d T, |canonicalGrad r z.1 j z.2| ≤ C := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (canonicalGrad_measurable hr.measurable j).abs measurable_const)).mpr ?_
  filter_upwards [hr.spatial] with u hu
  obtain ⟨V,hV,hb⟩ := hu.gradient
  filter_upwards [hb j,ae_restrict_of_ae (canonical_gradient hV j)] with x hx he
  exact he.symm ▸ hx

theorem canonical_top (A : Potential d) (hr : W1Reference r T c B C) (σ : ℝ) (j : Fin d) :
    MemLp (fun z : ℝ × Cell d => A.flux σ (canonicalGrad r) z.1 j z.2) ∞ (cellSlab d T) := by
  refine memLp_top_of_bound
    (A.flux_measurable (canonicalGrad_measurable hr.measurable) σ j).aestronglyMeasurable
    (A.limitBound σ C) ?_
  filter_upwards [ae_all_iff.mpr (canonical_bound hr)] with z hz
  change |A.act σ (canonicalGrad r z.1) j z.2| ≤ _
  exact A.act_bound_at σ j z.2 hz

theorem rate_integrable (A : Potential d) (hr : W1Reference r T c B C) (hT : 0 ≤ T)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hψ : PeriodicTest ψ) (σ : ℝ) :
    IntervalIntegrable (referenceRate A κ F r e σ ψ) volume 0 T := by
  unfold referenceRate
  refine (flux_integrable hr hT he hF hk hψ 0).sub
    (g := fun s => ∑ j, ∫ x, A.flux σ (canonicalGrad r) s j x * cellPartial j ψ x ∂torusVolume d) ?_
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  exact integrable_finset_sum univ fun j _ =>
    (((canonical_top A hr σ j).integrable le_top).mul_of_top_left
      (W1Reference.test_top (hψ.partial j) T)).integral_prod_left

theorem rate_mul (hψ : PeriodicTest ψ) (A : Potential d) (κ : KernelDistribution d)
    (F : Cell d → E) (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ s a : ℝ) :
    referenceRate A κ F r e σ (fun x => ψ x * a) s = referenceRate A κ F r e σ ψ s * a := by
  unfold referenceRate SingularFlow.flux
  rw [flux_mul hψ,sub_mul,sum_mul]
  have he : (fun x => ψ x * a) = a • ψ := funext fun x => mul_comm _ _
  rw [he]
  simp only [hψ.partial_smul,Pi.smul_apply,smul_eq_mul,mul_comm a,← mul_assoc,integral_mul_const]

end Skew

end

end JabinWang
