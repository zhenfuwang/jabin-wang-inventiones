import JabinWang.PairAction
import JabinWang.ParticleAction

/-!
# Intrinsic particle drift and divergence

The weak drift and entropy production use pair actions of the kernel and
its distributional divergence. The weighted score identities recover the
expressions in bounded potentials for any admissible decomposition.
-/

namespace JabinWang
open MeasureTheory Finset InteractionFields
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The external drift and the action of the kernel on each test gradient. -/
noncomputable def kernelParticleDrift (μ : Measure (ℝ × (Fin N → Cell d)))
    (F : Cell d → E) (κ : KernelDistribution d) (e : Fin d → E)
    (T : TestData (Fin N → Cell d) E N) : ℝ :=
  ∑ i, ((∫ z, ⟪F (z.2 i), T.grad i z⟫ ∂μ) +
    ∑ j, particleAction μ κ j i (fun z => ⟪T.grad i z, e j⟫))

/-- The action of the kernel divergence on the particle law. -/
noncomputable def kernelParticleDivergence (μ : Measure (ℝ × (Fin N → Cell d)))
    (κ : KernelDistribution d) : ℝ :=
  ∑ i, particleAction μ (kernelDiv κ) () i (fun _ => 1)

variable {μ : Measure (ℝ × (Fin N → Cell d))} [IsFiniteMeasure μ]
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K : ℝ} {F : Cell d → E} {e : Fin d → E}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {T : TestData (Fin N → Cell d) E N}

/-- The weighted relative position identities evaluate the drift in any
bounded pair of potentials. -/
theorem KernelSplit.drift_eq (hk : KernelSplit κ W U K) (hac : RelativeAC μ)
    (hv : ∀ i, MemLp (T.grad i) ⊤ μ)
    (hH : ∀ i k, Integrable (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k) μ)
    (hw : ∀ i l, i ≠ l → ∀ k, RelativeCoordinate μ i l (finProdFinEquiv.symm k).2
      (fun z => ⟪T.grad i z, e (finProdFinEquiv.symm k).1⟫)
      (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k)) :
    kernelParticleDrift μ F κ e T = uncenteredDrift μ F W U e u T := by
  let H := weightedTestDerivative e u T.grad ((torusTests N e).hessian T)
  refine sum_congr rfl fun i _ => ?_
  have hrow (a : Fin d) : particleAction μ κ a i (fun z => ⟪T.grad i z, e a⟫) =
      (∫ z, ⟪T.grad i z, e a⟫ * particleRow (U a) i z ∂μ) -
      ∑ j, ∫ z, H i (finProdFinEquiv (a, j)) z * particleRow (W a j) i z ∂μ := by
    refine hk.particleAction_eq (H := fun j => H i (finProdFinEquiv (a, j))) hac a i
      (((hv i).inner_const (𝕜 := ℝ) (e a)).integrable le_top) (fun _ => hH i _) ?_
    intro l hil j
    simpa only [Equiv.symm_apply_apply] using hw i l hil (finProdFinEquiv (a, j))
  simp_rw [hrow]
  rw [sum_sub_distrib, ← add_sub_assoc, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, H]

/-- The divergence term in the entropy balance agrees with minus the score
paired against the vector potential. -/
theorem KernelSplit.divergence_eq (hk : KernelSplit κ W U K) (hac : RelativeAC μ)
    (hu : ∀ i, MemLp (u i) 2 μ)
    (hw : ∀ i l, i ≠ l → ∀ j, RelativeCoordinate μ i l j (fun _ => 1)
      (fun z => ⟪u i z, e j⟫)) :
    kernelParticleDivergence μ κ = -scoreCross μ u (empiricalPotential e (kernelFields 0 U 0 0)) := by
  unfold kernelParticleDivergence scoreCross
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi (j : Fin d) : Integrable (fun z => ⟪u i z, e j⟫) μ :=
    ((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)
  have hm (j : Fin d) (_ : j ∈ univ) :
      Integrable (fun z => ⟪u i z, e j⟫ * particleRow (U j) i z) μ :=
    (hi j).mul_of_top_left (particleRow_memLp (hk.vector_meas j) (hk.vector_bound j) i)
  rw [hk.divAction_eq (H := fun j z => ⟪u i z, e j⟫) hac i (integrable_const 1) hi (hw i),
    ← integral_finset_sum univ hm]
  simp only [empiricalPotential, kernelFields, particleRow, inner_sum, real_inner_smul_right,
    mul_comm]

end JabinWang
