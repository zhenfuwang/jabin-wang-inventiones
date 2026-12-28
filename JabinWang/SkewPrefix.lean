import JabinWang.SkewDissipation
import JabinWang.PrefixEquation

/-!
# Moving tests up to arbitrary admissible times for the skew particle equation
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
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

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

/-- The equation integrated up to a specified time with both endpoint laws.
All skew terms are ordinary integrals of weak gradient components. -/
def EquationAt (A : Potential d) (q : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E) (F : Cell d → E)
    (κ : KernelDistribution d) (τ s : ℝ) : Prop :=
  let μ := particleLaw (base N d) q s
  ∀ φ, MovingConfiguration φ →
    PairLimits μ κ e (movingTest e φ) ∧ Integrable (regularParticleTest e F τ φ) μ ∧
    (∀ i j, Integrable (entry A w e φ i j) (region N d s)) ∧
    (∫ z, regularParticleTest e F τ φ z ∂μ) + particleInteraction μ κ e φ +
      current A w e φ s + observation q φ 0 = observation q φ s

theorem Selected.equation_at (h : Selected A ρ q w e F f κ τ T) (hT : 0 < T)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v,e j⟫|)
    (hk : KernelSplit κ W U K) (hF : StronglyMeasurable F)
    (hs : s ∈ Icc 0 T) (hi : ParticleCurrent q F s) : EquationAt A q w e F κ τ s := by
  intro φ hφ
  have hg := h.prepared.gradients hs.2
  obtain ⟨hp,_,hreg,hrate,hr⟩ := h.prepared.testing.rate_at (σN := τ) hs hg.fisher he hk hi hφ
  obtain ⟨hj,hu⟩ := current_integral A hg hs.1 hφ
  obtain ⟨_,htr⟩ := h.closed
  have hb := h.prepared.interior hT he hn hF hk _ hφ
  have heq := htr.moving_balance hs hφ (hrate.add hj) hb
  refine ⟨hp,hreg,entry_integrable A hg hφ,?_⟩
  apply eq_sub_iff_add_eq.mp
  exact ((congrArg₂ (· + ·) hr hu).trans (intervalIntegral.integral_add hrate hj).symm).trans
    heq.symm

/-- The original external current is automatically integrable on proper prefixes. -/
theorem Selected.equation_before (h : Selected A ρ q w e F f κ τ T) (hT : 0 < T)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v,e j⟫|)
    (hk : KernelSplit κ W U K) (hF : StronglyMeasurable F)
    (hs : s ∈ Ico 0 T) : EquationAt A q w e F κ τ s :=
  h.equation_at hT he hn hk hF ⟨hs.1,hs.2.le⟩ (h.prepared.testing.current_before he hn hF hs)

theorem zero_equationAt_iff : EquationAt 0 q w e F κ τ s ↔ ParticleEquationAt q q e F κ τ s := by
  simp only [EquationAt,entry_zero,integrable_zero,implies_true,true_and,current,
    integral_zero,sum_const_zero,add_zero]
  rfl

theorem flat_equationAt_iff :
    EquationAt A q 0 e F κ τ s ↔ ParticleEquationAt q q e F κ τ s := by
  have hz (φ : SpaceTime N d → ℝ) (i : Fin N) (j : Fin d) :
      entry A 0 e φ i j = fun _ => 0 := by
    funext z
    simp [entry]
  simp only [EquationAt,hz,integrable_zero,implies_true,true_and,current,
    integral_zero,sum_const_zero,add_zero]
  rfl

end Skew

end

end JabinWang
