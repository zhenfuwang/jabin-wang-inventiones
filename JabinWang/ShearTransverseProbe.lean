import JabinWang.ShearTransverseBounds

/-!
# The external term in the weak equation of a transverse observable
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

def along (i : Fin N) (u : Cell m → ℝ) (V : Fin m → Slab N m → ℝ) (z : Slab N m) :=
  ∑ j, cellPartial j u (readSite i z) * V j z

def external (e : Fin (m+1) → E) (F : Cell (m+1) → E) (i : Fin N) (j : Fin m) (z : Slab N m) :=
  ⟪F (z.2 i),e j.succ⟫

theorem along_bound (i : Fin N) (u : Cell m → ℝ) {V : Fin m → Slab N m → ℝ} {z : Slab N m}
    (hV : ∀ j, |V j z| ≤ A) : |along i u V z| ≤ A * slope u (readSite i z) := by
  rw [Green.slope,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hV _) (abs_nonneg _)

theorem probe_partial (he : Orthonormal ℝ e) (hu : PeriodicTest u)
    (i k : Fin N) (j : Fin (m+1)) (η : ℝ → ℝ) (z : Slab N m) :
    ⟪(movingTest e (probe i u η)).grad k z, e j⟫ = jointPartial k j (lift i u) z.2 * η z.1 := by
  simp only [probe,movingTest,configuration_grad_mul_const (lift_test hu i),
    real_inner_smul_left]
  rw [mul_comm]
  simp [jointPartial,configurationTest,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp he]

theorem probe_external (F : Cell (m+1) → E) (e : Fin (m+1) → E)
    (hu : PeriodicTest u) (i : Fin N) (η : ℝ → ℝ) (z : Slab N m) :
    (∑ k, ⟪F (z.2 k), (movingTest e (probe i u η)).grad k z⟫) =
      along i u (external e F i) z * η z.1 := by
  have hg (k) : ⟪F (z.2 k), (movingTest e (probe i u η)).grad k z⟫ =
      (∑ j, jointPartial k j (lift i u) z.2 * ⟪F (z.2 k),e j⟫) * η z.1 := by
    simp only [probe,movingTest,configuration_grad_mul_const (lift_test hu i),
      real_inner_smul_right]
    rw [mul_comm]
    simp [jointPartial,configurationTest,inner_sum,real_inner_smul_right]
  simp only [hg]
  rw [Finset.sum_eq_single i]
  · rw [Fin.sum_univ_succ,lift_first hu,zero_mul,zero_add]
    simp only [lift_succ hu]
    rfl
  · intro k _ hki
    simp [lift_other hu hki]
  simp

theorem regular_probe (F : Cell (m+1) → E) (e : Fin (m+1) → E) (σ : ℝ)
    (hu : PeriodicTest u) (hη : ContDiff ℝ ∞ η) (i : Fin N) (z : Slab N m) :
    regularParticleTest e F σ (probe i u η) z =
      u (readSite i z) * deriv η z.1 +
      (σ * lap u (readSite i z) + along i u (external e F i) z) * η z.1 := by
  rw [regularParticleTest,probe_external F e hu]
  simp only [probe]
  rw [deriv_const_mul _ (hη.differentiable (by simp) z.1),
    jointLaplacian_mul_const (lift_test hu i),lap_lift hu]
  simp only [lift,Function.comp_apply,readSite]
  ring

end Shear

end

end JabinWang
