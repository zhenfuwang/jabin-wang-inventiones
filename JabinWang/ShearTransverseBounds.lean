import JabinWang.GreenIntegrability
import JabinWang.ShearFormPerturbation
import JabinWang.PotentialCurrent

/-!
# Bounded transverse velocity with unrestricted longitudinal components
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

/-- Only the projections against the transverse basis vectors are
bounded. The longitudinal component can depend on all coordinates. -/
structure TransverseField (F : Cell (m+1) → E) (e : Fin (m+1) → E) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound : ∀ᵐ x ∂torusVolume (m+1), ∀ j : Fin m, |⟪F x, e j.succ⟫| ≤ A

/-- Bounded representatives of the transverse components on periodic
tests. Neither their values at the origin nor the first component of
the distribution are prescribed. -/
structure TransverseKernel (κ : KernelDistribution (m+1))
    (K : Fin m → Cell (m+1) → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  density : ∀ j : Fin m, KernelDensity κ j.succ (K j)
  bound : ∀ j x, |K j x| ≤ B

theorem Parallel.transverse (h : Parallel κ) : TransverseKernel κ 0 0 := by
  refine ⟨le_rfl,fun j => ⟨measurable_const,fun _ _ => rfl,integrable_zero _ _ _,?_⟩,by simp⟩
  intro φ hφ
  simp [h _ (Fin.succ_ne_zero j) φ hφ]

theorem TransverseKernel.add_parallel (h : TransverseKernel κ K B) (ha : Parallel τ) :
    TransverseKernel (κ + τ) K B := by
  refine ⟨h.nonneg,fun j => ?_,h.bound⟩
  have hd := h.density j
  exact ⟨hd.measurable,hd.periodic,hd.integrable,fun φ hφ => by
    simp only [Pi.add_apply,ha _ (Fin.succ_ne_zero j) φ hφ,add_zero,hd.action φ hφ]⟩

theorem transverse_zero (e : Fin (m+1) → E) : TransverseField 0 e 0 :=
  ⟨le_rfl,by simp⟩

theorem TransverseField.add_shear (h : TransverseField H e A) (he : Orthonormal ℝ e)
    (g : Cell m → ℝ) : TransverseField (field e g + H) e A := by
  refine ⟨h.nonneg,h.bound.mono fun x hx j => ?_⟩
  rw [Pi.add_apply,inner_add_left,show ⟪field e g x,e j.succ⟫ = 0 from
    congrFun (field_other he (Fin.succ_ne_zero j)) x,zero_add]
  exact hx j

theorem transverse_shear (he : Orthonormal ℝ e) (g : Cell m → ℝ) :
    TransverseField (field e g) e 0 := by
  simpa only [add_zero] using (transverse_zero e).add_shear he g

theorem TransverseField.of_bound (he : Orthonormal ℝ e) (hA : 0 ≤ A)
    (hf : ∀ᵐ x ∂torusVolume (m+1), ‖F x‖ ≤ A) : TransverseField F e A := by
  refine ⟨hA,hf.mono fun x hx j => (abs_real_inner_le_norm _ _).trans ?_⟩
  rwa [he.1 _,mul_one]

end Shear

end

end JabinWang
