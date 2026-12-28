import JabinWang.SkewDriftAction
import JabinWang.SkewPrefix

/-!
# Regrouping the two external currents on every prefix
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
  {t s T σ τ c B C R G : ℝ} {p : Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A A' : Potential d} {D : Cell d → E} {φ ψ : SpaceTime N d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

namespace Represents

variable (h : Represents (A.diff A') D e) (hq : GradientSlab q w e T)
    (hd : ParticleCurrent q D T)
include h hq hd

theorem balance_iff (hφ : MovingConfiguration φ) (F : Cell d → E) (τ a b c : ℝ) :
    let m := particleLaw (base N d) q T
    (Integrable (regularParticleTest e F τ φ) m ∧
      (∀ i j, Integrable (entry A w e φ i j) (region N d T)) ∧
      (∫ z, regularParticleTest e F τ φ z ∂m) + a + current A w e φ T + b = c) ↔
    (Integrable (regularParticleTest e (F + D) τ φ) m ∧
      (∀ i j, Integrable (entry A' w e φ i j) (region N d T)) ∧
      (∫ z, regularParticleTest e (F + D) τ φ z ∂m) + a + current A' w e φ T + b = c) := by
  intro m
  obtain ⟨hi,he⟩ := h.regular hq hd hφ F τ
  constructor
  · rintro ⟨hf,_,hb⟩
    exact ⟨hi.mp hf,entry_integrable A' hq hφ,by linarith only [hb,he hf]⟩
  rintro ⟨hf,_,hb⟩
  exact ⟨hi.mpr hf,entry_integrable A hq hφ,by linarith only [hb,he (hi.mpr hf)]⟩

theorem equation_iff (F : Cell d → E) :
    ParticleEquation A q w e F κ τ T ↔ ParticleEquation A' q w e (F + D) κ τ T := by
  unfold ParticleEquation
  exact forall_congr' fun _ => forall_congr' fun hφ => forall_congr' fun _ =>
    h.balance_iff hq hd hφ F τ _ _ _

theorem equationAt_iff (F : Cell d → E) :
    EquationAt A q w e F κ τ T ↔ EquationAt A' q w e (F + D) κ τ T := by
  unfold EquationAt
  exact forall_congr' fun _ => forall_congr' fun hφ =>
    and_congr_right' (h.balance_iff hq hd hφ F τ _ _ _)

theorem solution_iff (F : Cell d → E) :
    Solution A q w e F f κ τ T ↔ Solution A' q w e (F + D) f κ τ T := by
  constructor
  · intro hu
    exact ⟨hu.toProbabilityData,(h.equation_iff hq hd F).mp hu.equation,hu.gradient,
      hu.measurableGradient,hu.dissipation⟩
  intro hu
  exact ⟨hu.toProbabilityData,(h.equation_iff hq hd F).mpr hu.equation,hu.gradient,
    hu.measurableGradient,hu.dissipation⟩

end Represents

end Skew

end

end JabinWang
