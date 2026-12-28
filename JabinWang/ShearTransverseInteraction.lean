import JabinWang.ShearTransverseRows
import JabinWang.ShearTransverseProbe

/-!
# Exact interaction on one transverse observation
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

theorem interaction_probe (he : Orthonormal ℝ e) (hu : PeriodicTest u)
    (μ : Measure (Slab N m)) (i : Fin N) (η : ℝ → ℝ) (κ : KernelDistribution (m+1)) :
    particleInteraction μ κ e (probe i u η) =
    ∑ j : Fin m, particleAction μ κ j.succ i
      (fun z => cellPartial j u (readSite i z) * η z.1) := by
  simp only [particleInteraction,probe_partial he hu]
  rw [Finset.sum_eq_single i]
  · rw [Fin.sum_univ_succ,lift_first hu]
    simp only [zero_mul,action_zero_weight,zero_add,lift_succ hu]
    rfl
  · intro k _ hki
    simp only [lift_other hu hki,zero_mul,action_zero_weight,Finset.sum_const_zero]
  simp

theorem TransverseKernel.interaction (hk : TransverseKernel κ K B)
    (he : Orthonormal ℝ e) (hu : PeriodicTest u) (hη : Continuous η)
    (i : Fin N) (ρ : ℝ → State N m → ℝ) (T : ℝ)
    [IsFiniteMeasure (particleLaw (base N m) ρ T)] :
    let μ := particleLaw (base N m) ρ T
    let v := fun z => along i u (transverseRow K i) z * η z.1
    Integrable v μ ∧ particleInteraction μ κ e (probe i u η) = ∫ z, v z ∂μ := by
  intro μ v
  let b (j : Fin m) := fun z : Slab N m => cellPartial j u (readSite i z) * η z.1
  have hi (j : Fin m) : Integrable (b j) μ := continuous_particle_integrable
    (((hu.partial j).1.continuous.comp (readSite_continuous m i)).mul (hη.comp continuous_fst))
  have ha : RelativeAC μ := fun k l hkl => relative_ae_particleLaw ρ T k l hkl
  have hr (j : Fin m) := hk.row_action ha (hi j) i j
  have hv : v = fun z => ∑ j, b j z * transverseRow K i j z := by
    funext z
    dsimp only [v,along,b]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [hv,interaction_probe he hu,integral_finset_sum _ (fun j _ => (hr j).1)]
  exact ⟨integrable_finset_sum _ (fun j _ => (hr j).1),Finset.sum_congr rfl fun j _ => (hr j).2⟩

end Shear

end

end JabinWang
