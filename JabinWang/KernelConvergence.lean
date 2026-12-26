import JabinWang.RowDisplacements
import JabinWang.IntegrableParticle

/-!
# Stability of both singular terms in Definition 2

Distributional convergence of K implies distributional convergence of
its divergence. A uniform bound on the combined norm in Theorem 1 then
gives convergence against a fixed entropy solution. The approximants
can themselves be distributions.
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped Topology RealInnerProductSpace

variable {d N : ℕ} {κ : KernelDistribution d} {A : ℕ → KernelDistribution d}
  {μ : Measure (ℝ × (Fin N → Cell d))}
  {b : ℝ × (Fin N → Cell d) → ℝ} {H : Fin d → ℝ × (Fin N → Cell d) → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {φ : ℝ × (Fin N → Cell d) → ℝ}

/-- Boundedness is in the sum of the two infimum norms in Definition 1.
Only the kernel is tested for convergence. -/
structure KernelConvergence (A : ℕ → KernelDistribution d) (κ : KernelDistribution d) : Prop where
  terms : ∀ n, NegSobolev (A n) ∧ NegSobolev (kernelDiv (A n))
  limit : NegSobolev κ ∧ NegSobolev (kernelDiv κ)
  bounded : ∃ B, ∀ n, kernelNorm (A n) ≤ B
  tests : ∀ a ψ, PeriodicTest ψ → Tendsto (fun n => A n a ψ) atTop (𝓝 (κ a ψ))

namespace KernelConvergence

theorem kernel (h : KernelConvergence A κ) : BoundedActionConvergence A κ := by
  obtain ⟨B, hb⟩ := h.bounded
  exact ⟨fun n => (h.terms n).1, h.limit.1,
    ⟨B, fun n => (le_add_of_nonneg_right (negativeNorm_nonneg _)).trans (hb n)⟩, h.tests⟩

theorem divergence (h : KernelConvergence A κ) :
    BoundedActionConvergence (fun n => kernelDiv (A n)) (kernelDiv κ) := by
  obtain ⟨B, hb⟩ := h.bounded
  refine ⟨fun n => (h.terms n).2, h.limit.2,
    ⟨B, fun n => (le_add_of_nonneg_left (negativeNorm_nonneg _)).trans (hb n)⟩, ?_⟩
  intro _ ψ hψ
  exact (tendsto_finset_sum univ fun j _ => h.tests j _ (hψ.partial j)).neg

theorem particle (h : KernelConvergence A κ) (ha : RelativeAC μ) (i : Fin N) (a : Fin d)
    (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j)) :
    Tendsto (fun n => particleAction μ (A n) a i b) atTop (𝓝 (particleAction μ κ a i b)) := by
  obtain ⟨P, G, hp⟩ := ha.displacements i hb hH hw
  rw [hp.kernel ha hb hH hw (kernelSplit_chosen h.limit.1 h.limit.2)]
  exact (hp.convergence h.kernel a).congr' (Eventually.of_forall fun n =>
    (hp.kernel ha hb hH hw (kernelSplit_chosen (h.terms n).1 (h.terms n).2) a).symm)

theorem particle_div (h : KernelConvergence A κ) (ha : RelativeAC μ) (i : Fin N)
    (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j)) :
    Tendsto (fun n => particleAction μ (kernelDiv (A n)) () i b) atTop
      (𝓝 (particleAction μ (kernelDiv κ) () i b)) := by
  obtain ⟨P, G, hp⟩ := ha.displacements i hb hH hw
  rw [hp.divergence ha hb hH hw (kernelSplit_chosen h.limit.1 h.limit.2)]
  exact (hp.convergence h.divergence ()).congr' (Eventually.of_forall fun n =>
    (hp.divergence ha hb hH hw (kernelSplit_chosen (h.terms n).1 (h.terms n).2)).symm)

/-- Convergence of the full time-position interaction in (6). -/
theorem drift (h : KernelConvergence A κ) (ht : PairTests μ e) (hφ : MovingConfiguration φ) :
    Tendsto (fun n => particleInteraction μ (A n) e φ) atTop
      (𝓝 (particleInteraction μ κ e φ)) := by
  obtain ⟨hfin, ha, u, _, _, hw⟩ := ht
  have hr := hw φ hφ
  let T := movingTest e φ
  let D := weightedTestDerivative e u T.grad ((torusTests N e).hessian T)
  refine tendsto_finset_sum univ fun i _ => tendsto_finset_sum univ fun j _ =>
    h.particle (H := fun a => D i (finProdFinEquiv (j, a))) ha i j
      (((hr.1 i).inner_const (𝕜 := ℝ) (e j)).integrable le_top) (fun _ => hr.2.1 i _) ?_
  intro l hil a
  simpa only [Equiv.symm_apply_apply] using hr.2.2 i l hil (finProdFinEquiv (j, a))

/-- Convergence of the full integrated divergence in (8). -/
theorem production (h : KernelConvergence A κ) (ht : PairTests μ e) :
    Tendsto (fun n => kernelParticleDivergence μ (A n)) atTop
      (𝓝 (kernelParticleDivergence μ κ)) := by
  obtain ⟨hfin, ha, u, hu, hr, _⟩ := ht
  refine tendsto_finset_sum univ fun i _ =>
    h.particle_div (H := fun j z => ⟪u i z, e j⟫) ha i (integrable_const 1) ?_ (hr i)
  exact fun j => ((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)

end KernelConvergence
end JabinWang
