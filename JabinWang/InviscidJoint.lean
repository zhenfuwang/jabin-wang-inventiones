import JabinWang.InviscidEquation
import JabinWang.FunctionEquation

/-!
# A weak particle equation for the two kernel classes

For permutation invariant tests the odd singularity cancels in the
sum over ordered pairs. The weak equation therefore takes the sum
before integration. The ordinary equation with absolutely integrable
individual terms implies this formulation without any symmetry
assumption on the particle density.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset
open scoped RealInnerProductSpace ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {K : Fin d → Cell d → ℝ} {τ t : ℝ} {φ : ℝ × (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

def InvariantTest (φ : ℝ × (Fin N → Cell d) → ℝ) : Prop :=
  ∀ q x (π : Equiv.Perm (Fin N)), φ (q, x ∘ π) = φ (q, x)

noncomputable def jointDrift (K : Fin d → Cell d → ℝ)
    (φ : ℝ × (Fin N → Cell d) → ℝ) (z : ℝ × (Fin N → Cell d)) :=
  ∑ i, ∑ j, (∑ l ∈ univ.erase i,
    jointPartial i j (fun x => φ (z.1, x)) z.2 * K j (z.2 i - z.2 l)) / N

noncomputable def jointGenerator (e : Fin d → E) (F : Cell d → E)
    (K : Fin d → Cell d → ℝ) (τ : ℝ)
    (φ : ℝ × (Fin N → Cell d) → ℝ) (z : ℝ × (Fin N → Cell d)) :=
  regularParticleTest e F τ φ z + jointDrift K φ z

def JointEquation (ρ : ℝ → (Fin N → Cell d) → ℝ) (e : Fin d → E) (F : Cell d → E)
    (K : Fin d → Cell d → ℝ) (τ t : ℝ) : Prop :=
  let μ := particleLaw (jointVolume N d) ρ t
  ∀ φ, MovingConfiguration φ → InvariantTest φ → CompactTime t φ →
    Integrable (regularParticleTest e F τ φ) μ ∧ Integrable (jointDrift K φ) μ ∧
    (∫ z, jointGenerator e F K τ φ z ∂μ) + (∫ x, ρ 0 x * φ (0, x) ∂jointVolume N d) = 0

theorem jointDrift_integral (he : Orthonormal ℝ e)
    (hi : ∀ i j, PairIntegrable μ i (fun z => ⟪(movingTest e φ).grad i z, e j⟫) (K j)) :
    Integrable (jointDrift K φ) μ ∧ (∫ z, jointDrift K φ z ∂μ) =
      functionInteraction μ K e φ := by
  let v (i : Fin N) (j : Fin d) (l : Fin N) (z : ℝ × (Fin N → Cell d)) :=
    jointPartial i j (fun x => φ (z.1, x)) z.2 * K j (z.2 i - z.2 l)
  have hg (i j) (z : ℝ × (Fin N → Cell d)) :
      ⟪(movingTest e φ).grad i z, e j⟫ = jointPartial i j (fun x => φ (z.1, x)) z.2 := by
    simp [jointPartial, movingTest, configurationTest, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he]
  simp_rw [hg] at hi
  have hv (i j l) (hl : l ∈ univ.erase i) : Integrable (v i j l) μ :=
    hi i j l (ne_of_mem_erase hl).symm
  have hw (i j) (_ : j ∈ Finset.univ) :=
    (integrable_finset_sum (univ.erase i) (hv i j)).div_const (N : ℝ)
  have hu (i) (_ : i ∈ Finset.univ) := integrable_finset_sum univ (hw i)
  refine ⟨integrable_finset_sum univ hu, ?_⟩
  unfold jointDrift functionInteraction pairRow
  simp_rw [hg]
  rw [integral_finset_sum univ hu]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum univ (hw i)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_div, integral_finset_sum _ (hv i j)]

theorem joint_of_function (he : Orthonormal ℝ e)
    (h : FunctionParticleEquation ρ e F K τ t) : JointEquation ρ e F K τ t := by
  intro ψ hψ _ hc
  obtain ⟨hi, heq⟩ := h.2 ψ hψ hc
  obtain ⟨hj, hv⟩ := jointDrift_integral he (h.1 ψ hψ hc)
  refine ⟨hi, hj, ?_⟩
  unfold jointGenerator
  rw [integral_add hi hj, hv]
  exact heq

theorem InvariantTest.mul_time (h : InvariantTest φ) (η : ℝ → ℝ) :
    InvariantTest (fun z => φ z * η z.1) := fun q x π => congrArg (· * η q) (h q x π)

theorem generator_cutoff (hφ : MovingConfiguration φ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (e : Fin d → E) (F : Cell d → E) (K : Fin d → Cell d → ℝ) (τ : ℝ)
    (z : ℝ × (Fin N → Cell d)) :
    jointGenerator e F K τ (fun z => φ z * η z.1) z =
      φ z * deriv η z.1 + jointGenerator e F K τ φ z * η z.1 := by
  have hd : ContDiff ℝ ∞ (fun s => φ (s, z.2)) :=
    hφ.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hb : jointDrift K (fun z => φ z * η z.1) z = jointDrift K φ z * η z.1 := by
    simp only [jointDrift, jointPartial_mul_const (hφ.slice z.1), sum_mul, div_mul_eq_mul_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (· / (N : ℝ)) (sum_congr rfl fun l _ => mul_right_comm _ _ _)
  unfold jointGenerator regularParticleTest
  rw [hb, deriv_fun_mul (hd.differentiable (by simp) z.1) (hη.differentiable (by simp) z.1)]
  simp only [jointLaplacian_mul_const (hφ.slice z.1),
    movingTest, configuration_grad_mul_const (hφ.slice z.1), real_inner_smul_right,
    ← mul_sum]
  ring

end JabinWang.Inviscid
