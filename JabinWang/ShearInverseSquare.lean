import JabinWang.ShearLogBudget

/-!
# Integrable inverse-square occupation in transverse dimension above two
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {θ : ℝ} {c : Cell m}

theorem source_zero (hδ : 0 < δ) (y : Cell m) :
    ((m:ℝ) - 2) * barrier δ 1 y + charge δ 0 y - 1 ≤ source δ 0 y := by
  simpa only [zero_add, mul_one, show barrier δ 0 y = 1 by simp [barrier]] using
    source_lower hδ (le_refl 0) y

theorem constant_test (hu : PeriodicTest u) (C : ℝ) : PeriodicTest (fun y => C * u y) :=
  ⟨contDiff_const.mul hu.1, fun z y => congrArg (C * ·) (hu.2 z y)⟩

variable {f : Cell (m+1) → ℝ}

/-- At exponent two, the only initial moment needed is finite entropy. -/
theorem inverse_square (hm : 2 < m) (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : Proposition1Solution p ρ w e (field e g) f κ θ σ T)
    (hp : FiniteEntropyDensity (base N m) p) (hT : 0 ≤ T) (hσ : 0 < σ) (i : Fin N) :
    let μ := particleLaw (base N m) ρ T
    Integrable (fun z => power 2 (observe i z.2)) μ ∧
    (∫ z, power 2 (observe i z.2) ∂μ) ≤
      distanceFactor m * (occupationCost p σ T / (m - 2)) := by
  haveI := particleLaw_finite (ν := torusVolume (m+1)) h.measurable h.nonneg h.mass
  have hm' : 1 < m := by omega
  have hm₀ : 0 < m := by omega
  have hb : 0 < (m:ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hm)
  have ha := observe_ae ρ T i (radius_regular hm₀)
  have hf : Measurable (fun z : Slab N m => observe i z.2) :=
    (observe i).continuous.measurable.comp measurable_snd
  have hv := barrier_fatou (p := fun _ => 1)
    (B := occupationCost p σ T / (m - 2)) hm₀ zero_le_one hf ha
    measurable_const (ae_of_all _ fun _ => zero_le_one)
  simp only [one_mul, mul_one, rpow_one] at hv
  apply hv
  intro δ hδ
  have hu := barrier_test m hδ.1 1
  have hh := log_budget hm' he hk h hp hT hσ hδ (constant_test hu ((m:ℝ) - 2))
    (fun y => (sub_le_sub (le_add_of_nonneg_right
      (charge_nonneg hδ.1 (le_refl 0) y)) le_rfl).trans (source_zero hδ.1 y)) i 0
  simp only [add_zero, integral_const_mul] at hh
  rw [visit_integral ρ T i hu.1.continuous.measurable] at hh
  exact ⟨continuous_particle_integrable (hu.1.continuous.comp
    ((observe i).continuous.comp continuous_snd)), (le_div_iff₀' hb).mpr hh⟩

theorem critical_occupation (hm : 2 < m) (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : Proposition1Solution p ρ w e (field e g) f κ θ σ T)
    (hp : FiniteEntropyDensity (base N m) p) (hT : 0 ≤ T) (hσ : 0 < σ) :
    Occupation ρ T 2 :=
  fun i => (inverse_square hm he hk h hp hT hσ i).1

end

end Shear

end JabinWang
