import JabinWang.ExistenceCriticalEquation

/-!
# Separate limits for the regular term and the singular interaction
-/

namespace JabinWang

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {T K : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Initial N d} {v : Population N d T} {φ : SpaceTime N d → ℝ}
  {F : Cell d → E} {G : ℕ → Cell d → E} {U : Ultrafilter ℕ}
  {q : ℕ → Population N d T} {δ : ℝ}

namespace System

variable (L : System d E)

theorem test_top (h : ∀ j, MemLp (fieldComponent L.F L.e j) ⊤ (torusVolume d))
    (hφ : MovingConfiguration φ) (T : ℝ) :
    MemLp (regularParticleTest L.e L.F L.σ φ) ⊤ (region N d T) := by
  rw [funext (L.regular_eq φ)]
  refine (dt_top T hφ).add (memLp_finset_sum _ fun i _ => memLp_finset_sum _ fun j _ => ?_)
  have hb := dx_moving hφ i j
  exact ((lift_top (T := T) (h j) i).mul' (moving_top T hb)).add
    ((moving_top T (dx_moving hb i j)).mul_const L.σ)

theorem interaction_limit (h : ∀ j, MemLp (fieldComponent L.F L.e j) ⊤ (torusVolume d))
    (hl : PopulationLimit U q v) (hq : ∀ n, (q n).FiniteCost ∧ Gradient (q n))
    (hv : v.FiniteCost) (hg : Gradient v) (hφ : MovingConfiguration φ) :
    Tendsto (fun n => particleInteraction (law (q n) T) L.κ L.e φ) U
      (𝓝 (particleInteraction (law v T) L.κ L.e φ)) := by
  have ht := (hl _ (L.generator_integrand hφ T).observable).sub
    (hl.integral (L.test_top h hφ T))
  simp only [L.generator_integral hv hg hφ,
    L.generator_integral (hq _).1 (hq _).2 hφ,add_sub_cancel_left] at ht
  exact ht

theorem regular_limit (h : UniformFormApproximation F L.f L.e G)
    (hF : BoundedDivergence F L.f L.e) (h₀ : G 0 = L.F) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (hc : ∀ n, MomentControl P δ (q n)) (hφ : MovingConfiguration φ) :
    Integrable (regularParticleTest L.e F L.σ φ) (law v T) ∧
      Tendsto (fun n => ∫ z, regularParticleTest L.e (G n) L.σ φ z ∂law (q n) T) U
        (𝓝 (∫ z, regularParticleTest L.e F L.σ φ z ∂law v T)) := by
  have hb := h.bounded 0
  obtain ⟨hi,ha⟩ := UniformDrift.driftChange_limit h hF hl hU hT hδ hc hφ
  rw [h₀] at hb hi ha
  have ht := L.test_top hb hφ T
  have hv := integrable_law_top v le_rfl ht
  rw [funext (regular_change F L.F L.e L.σ φ), integral_add hv hi]
  refine ⟨hv.add hi,((hl.integral ht).add ha).congr' (Eventually.of_forall fun n => ?_)⟩
  have hj := (UniformDrift.driftChange_approx h hφ (q n) n).1
  rw [h₀] at hj
  dsimp only
  rw [funext (regular_change (G n) L.F L.e L.σ φ)]
  exact (integral_add (integrable_law_top _ le_rfl ht) hj).symm

end System

end

end Existence

end JabinWang
