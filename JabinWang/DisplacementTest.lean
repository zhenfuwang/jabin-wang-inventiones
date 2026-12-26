import JabinWang.ActionConvergence
import JabinWang.TorusWeight
import JabinWang.PairAction

/-!
# Weighted displacements as periodic W^{1,1} tests

Push the particle weight and its relative derivatives through a
displacement map. The resulting densities depend on the particle law
and test alone. Both the kernel and its divergence act on these tests.
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
  {X : Ω → Cell d} {b : Ω → ℝ} {H : Fin d → Ω → ℝ}
  {p k : Cell d → ℝ} {G : Fin d → Cell d → ℝ} {B : ℝ}

structure DisplacementTest (μ : Measure Ω) (X : Ω → Cell d) (b : Ω → ℝ)
    (H : Fin d → Ω → ℝ) (p : Cell d → ℝ) (G : Fin d → Cell d → ℝ) : Prop
    extends TorusW11 p G where
  position : Measurable X
  weight : Integrable b μ
  derivative : ∀ j, Integrable (H j) μ
  density : TorusWeight μ X b p
  grad_density : ∀ j, TorusWeight μ X (H j) (G j)

theorem exists_displacementTest (hx : Measurable X)
    (ha : ∀ {P : Cell d → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ z ∂μ, P (X z))
    (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ j ψ, PeriodicTest ψ →
      (∫ z, b z * cellPartial j ψ (X z) ∂μ) = -(∫ z, H j z * ψ (X z) ∂μ)) :
    ∃ p G, DisplacementTest μ X b H p G := by
  obtain ⟨p, hp⟩ := exists_torusWeight hx ha hb
  choose G hg using fun j => exists_torusWeight hx ha (hH j)
  exact ⟨p, G, ⟨hp.periodic, hp.integrable, fun j => (hg j).periodic,
    fun j => (hg j).integrable, fun j => hp.partial (hg j) hx hb (hH j) (hw j)⟩,
    hx, hb, hH, hp, hg⟩

theorem TorusWeight.smooth_pair (h : TorusWeight μ X b p) (hx : Measurable X)
    (hb : Integrable b μ) (hm : Measurable k)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun j => (a j : ℝ)))
    (hB : ∀ x, |k x| ≤ B) :
    Tendsto (fun n => ∫ x, k x * smoothSeq volume p n x ∂torusVolume d) atTop
      (𝓝 (∫ z, b z * k (X z) ∂μ)) := by
  have hm' : MemLp k ∞ (torusVolume d) :=
    memLp_top_of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)
  have hi : Integrable (fun z => b z * k (X z)) μ :=
    hb.mul_of_top_left (memLp_top_of_bound (hm.comp hx).aestronglyMeasurable B
      (ae_of_all _ fun _ => hB _))
  rw [← (h.eval hm hp hi).2]
  have ht := ((smoothSeq_torus_L1 (periodic_locallyIntegrable h.periodic h.integrable)).smul_of_bounded
    hm').integral
  simpa only [smul_eq_mul, Pi.mul_apply, mul_comm (k _) (p _)] using ht

variable {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ}

theorem DisplacementTest.kernel (h : DisplacementTest μ X b H p G)
    (hk : KernelSplit κ W U B) (a : Fin d) :
    sobolevAction κ a p = (∫ z, b z * U a (X z) ∂μ) -
      ∑ j, ∫ z, H j z * W a j (X z) ∂μ := by
  have hu := h.density.smooth_pair h.position h.weight (hk.vector_meas a)
    (hk.vector_per a) (hk.vector_bound a)
  have hv (j) := (h.grad_density j).smooth_pair h.position (h.derivative j) (hk.matrix_meas a j)
    (hk.matrix_per a j) (hk.matrix_bound a j)
  apply Tendsto.limUnder_eq
  refine (hu.sub (tendsto_finset_sum univ fun j _ => hv j)).congr' (Eventually.of_forall fun n => ?_)
  simp only [hk.action a _ (h.test n), h.test_grad]

theorem DisplacementTest.divergence (h : DisplacementTest μ X b H p G)
    (hk : KernelSplit κ W U B) :
    sobolevAction (kernelDiv κ) () p = -(∑ j, ∫ z, H j z * U j (X z) ∂μ) := by
  have hv (j) := (h.grad_density j).smooth_pair h.position (h.derivative j) (hk.vector_meas j)
    (hk.vector_per j) (hk.vector_bound j)
  apply Tendsto.limUnder_eq
  refine (tendsto_finset_sum univ fun j _ => hv j).neg.congr' (Eventually.of_forall fun n => ?_)
  simp only [hk.divergence _ (h.test n), h.test_grad]

end JabinWang
