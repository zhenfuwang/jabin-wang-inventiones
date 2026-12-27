import JabinWang.FluidNormalization
import JabinWang.VortexVanishingViscosity
import JabinWang.Theorem1Interior

/-!
# Viscosity-uniform vorticity and velocity observables for smooth fluids
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


variable {N : ℕ} {T a c C δ : ℝ} {p : Scalar}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ → (Fin N → Cell 2) → ℝ}

def observableConstant (C a : ℝ) := riskConstant C / a ^ 2

/-- Uniform mean-square bounds for all measurable unit tests. -/
def Observations (ρ : ℝ → (Fin N → Cell 2) → ℝ) (u : Velocity) (T a C δ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ ψ : Cell 2 → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
    vorticityMSE a 1 (ρ t) (fun x => curl u (t,x)) ψ ≤ observableConstant C a * δ ∧
      ∀ i, velocityMSE a (ρ t) u t i ψ ≤ probeBound i ^ 2 * observableConstant C a * δ

theorem Equation5.observe {v : ℝ → Cell 2 → ℝ} (he : Equation5 u p σ T)
    (hu : SmoothVelocity u) (hm : ∀ t ∈ Icc 0 T, ∀ j, mean (u j) t = 0)
    (ha : 0 < a) (hv : ReferenceVersion (normalized u a) v T c)
    (hT : 0 < T) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hobs : ProductEstimates ρ (normalized u a) T C δ) :
    Observations ρ u T a C δ := by
  have heq : EqOn v (normalized u a) (Icc 0 T) :=
    hv.toTraceReference.eq_of_continuous hT
      (normalized_smooth hu a).1.continuous.continuousOn hv.agree
  intro s hs ψ hψ hb
  have hx : empiricalRisk (torusVolume 2) (ρ s) (v s) ≤
      intervalEmpiricalRisk ρ (normalized u a) T := by
    rw [heq hs]
    exact le_iSup₂_of_le s hs le_rfl
  have hr : restore a 1 v s = fun x => curl u (s,x) := by
    rw [← normalized_restore ha u s]
    funext x
    rw [restore, restore, heq hs]
  have he' (θ : Cell 2 → ℝ) (hθ : Measurable θ) (hb' : ∀ x, |θ x| ≤ 1) :
      vorticityMSE a 1 (ρ s) (fun x => curl u (s,x)) θ ≤ observableConstant C a * δ := by
    have hle : empiricalMSE (torusVolume 2) (ρ s) (v s) θ ≤ riskConstant C * δ :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (riskConstant_nonneg hC) hδ)).mp
        ((empiricalMSE_le_risk hθ hb').trans (hx.trans hobs.empirical))
    rw [← hr, vorticityMSE_eq _ hv.toTraceReference hs hθ hb', observableConstant,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hle (sq_nonneg _)
  refine ⟨he' ψ hψ hb, fun i => ?_⟩
  rw [he.velocityMSE_eq hu (hm s hs) hs _ _ i hψ hb, mul_assoc]
  exact mul_le_mul_of_nonneg_left (he' (probe i ψ) (probe_measurable i hψ)
    (probe_bound i hb)) (sq_nonneg _)

theorem Equation5.uniform_particles (he : Equation5 u p σ T) (hu : SmoothVelocity u)
    (hp : Smooth p) (hT : 0 < T) (hσ : 0 ≤ σ) (e : OrthonormalBasis (Fin 2) ℝ E)
    (hm : ∀ t ∈ Icc 0 T, ∀ j, mean (u j) t = 0)
    (ha : 0 < a) (hc : 0 < c) (hr : SmoothReference (normalized u a) T c) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ τ : ℝ, 0 < τ →
      (∃ q : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw q e (normalized u a 0) (1/a) τ T) ∧
      ∀ q : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw q e (normalized u a 0) (1/a) τ T →
        ProductEstimates q (normalized u a) T C (errorScale N σ τ) ∧
        Observations q u T a C (errorScale N σ τ) := by
  have hw := he.normalized_equation hu hp hT hm ha
  obtain ⟨v,c',M,U,G,h⟩ := smooth_comparison e hT hσ hc hr hw
  obtain ⟨C,hC,hall⟩ := theorem2_product_vorticity e hT hσ hc hr hw
  refine ⟨C,hC,fun N hN τ hτ => ⟨(hall N hN τ hτ).1,fun q hq => ?_⟩⟩
  have hest := (hall N hN τ hτ).2 q hq
  exact ⟨hest, he.observe hu hm ha h.family.reference hT hC.le
    (by unfold errorScale; positivity) hest⟩

end

end Fluid

end JabinWang
