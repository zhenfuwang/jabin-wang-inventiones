import JabinWang.SkewSiteAction
import JabinWang.ExistenceDriftChange

/-!
# Transferring a skew current into the regular test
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
  {t s T σ τ c B C R G h : ℝ} {p : Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A A' : Potential d} {D : Cell d → E} {φ ψ : SpaceTime N d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

open Existence (componentChange driftChange regular_change)

theorem diff_current (A A' : Potential d) (hq : GradientSlab q w e T)
    (hφ : MovingConfiguration φ) :
    current (A.diff A') w e φ T = current A w e φ T - current A' w e φ T := by
  have he (i : Fin N) (j : Fin d) (z : SpaceTime N d) :
      entry (A.diff A') w e φ i j z = entry A w e φ i j z - entry A' w e φ i j z := by
    simp only [entry,rotated,Potential.diff,sub_mul,sum_sub_distrib,mul_sub]
  simp only [current,he,integral_sub (entry_integrable A hq hφ _ _)
    (entry_integrable A' hq hφ _ _),sum_sub_distrib]

theorem Represents.drift_integral (h : Represents A D e) (hq : GradientSlab q w e T)
    (hd : ParticleCurrent q D T) (hφ : MovingConfiguration φ) (F : Cell d → E) :
    let m := particleLaw (base N d) q T
    Integrable (driftChange (F + D) F e φ) m ∧
      (∫ z, driftChange (F + D) F e φ z ∂m) = current A w e φ T := by
  intro m
  have he (j x) : componentChange (F + D) F e j x = ⟪D x,e j⟫ := by
    simp [componentChange,fieldComponent,inner_add_left]
  have hi := h.site_current hq hd hφ
  have hj (i : Fin N) (_ : i ∈ univ) := integrable_finset_sum univ fun j _ => (hi i).1 j
  unfold driftChange
  simp only [he]
  refine ⟨integrable_finset_sum univ hj,?_⟩
  rw [integral_finset_sum univ hj]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum univ fun j _ => (hi i).1 j]
  exact (hi i).2

/-- The matrix term and ordinary field term can be regrouped, with the
same weak gradient and no change to the interaction action. -/
theorem Represents.regular (h : Represents (A.diff A') D e) (hq : GradientSlab q w e T)
    (hd : ParticleCurrent q D T) (hφ : MovingConfiguration φ) (F : Cell d → E) (τ : ℝ) :
    let m := particleLaw (base N d) q T
    (Integrable (regularParticleTest e F τ φ) m ↔
      Integrable (regularParticleTest e (F + D) τ φ) m) ∧
    (Integrable (regularParticleTest e F τ φ) m →
      (∫ z, regularParticleTest e F τ φ z ∂m) + current A w e φ T =
        (∫ z, regularParticleTest e (F + D) τ φ z ∂m) + current A' w e φ T) := by
  intro m
  obtain ⟨hi,he⟩ := h.drift_integral hq hd hφ F
  rw [diff_current A A' hq hφ] at he
  rw [funext (regular_change (F + D) F e τ φ)]
  constructor
  · exact ⟨fun hf => hf.add hi,fun hf => by
      simpa only [Pi.sub_def,add_sub_cancel_right] using hf.sub hi⟩
  intro hf
  rw [integral_add hf hi,he]
  ring

end Skew

end

end JabinWang
