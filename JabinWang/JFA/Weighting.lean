import JabinWang.JFA.WalkLyapunov
import JabinWang.ExistenceVacuum
import JabinWang.EntropyCompactness

/-!
# Passing between volume and a finite reference measure

A positive weight changes the underlying measure without changing null
sets. The same change of variables works for probability densities,
signed currents, and their pairings with bounded Borel functions.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped ENNReal Topology
variable {Y I : Type*} [MeasurableSpace Y] {m : Measure Y} {p q : Y → ℝ}
  {l : Filter I} {u : I → Y → ℝ}

structure Weighting (m : Measure Y) where
  g : Y → ℝ
  measurable : Measurable g
  positive : ∀ y, 0 < g y

namespace Weighting
variable (G : Weighting m)

def base := lawOfDensity m G.g
def scale (p : Y → ℝ) (y : Y) := p y / G.g y
def restore (q : Y → ℝ) (y : Y) := G.g y * q y

theorem nonneg : ∀ᵐ y ∂m, 0 ≤ G.g y := ae_of_all _ fun y => (G.positive y).le

theorem ae_eq : ae G.base = ae m := by
  apply le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
  intro s hs
  change ∀ᵐ y ∂m, y ∈ s
  have h : ∀ᵐ y ∂G.base, y ∈ s := hs
  rw [base,lawOfDensity,ae_withDensity_iff G.measurable.ennreal_ofReal] at h
  exact h.mono fun y hy => hy (ENNReal.ofReal_ne_zero_iff.mpr (G.positive y))

theorem scale_measurable (hp : Measurable p) : Measurable (G.scale p) := hp.div G.measurable

theorem restore_measurable (hp : Measurable p) : Measurable (G.restore p) := G.measurable.mul hp

@[simp] theorem restore_scale (p : Y → ℝ) : G.restore (G.scale p) = p :=
  funext fun y => mul_div_cancel₀ (p y) (G.positive y).ne'

@[simp] theorem scale_restore (p : Y → ℝ) : G.scale (G.restore p) = p :=
  funext fun y => mul_div_cancel_left₀ (p y) (G.positive y).ne'

theorem integral (q : Y → ℝ) : (∫ y, q y ∂G.base) = ∫ y, G.restore q y ∂m :=
  density_integral G.measurable G.nonneg q

theorem integrable (q : Y → ℝ) : Integrable q G.base ↔ Integrable (G.restore q) m :=
  density_integrable G.measurable G.nonneg q

theorem integral_scale (p : Y → ℝ) : (∫ y, G.scale p y ∂G.base) = ∫ y, p y ∂m := by
  rw [G.integral,restore_scale]

theorem integrable_scale (p : Y → ℝ) : Integrable (G.scale p) G.base ↔ Integrable p m := by
  rw [G.integrable,restore_scale]

theorem paired (p f : Y → ℝ) :
    (∫ y, G.scale p y * f y ∂G.base) = ∫ y, p y * f y ∂m := by
  rw [G.integral]
  simp only [restore,scale,← mul_assoc,mul_div_cancel₀ _ (G.positive _).ne']

theorem scale_density (hp : Density m p) : Density G.base (G.scale p) :=
  ⟨G.scale_measurable hp.measurable,fun y => div_nonneg (hp.nonneg y) (G.positive y).le,
    (G.integral_scale _).trans hp.mass⟩

theorem restore_density (hq : Density G.base q) : Density m (G.restore q) :=
  ⟨G.restore_measurable hq.measurable,fun y => mul_nonneg (G.positive y).le (hq.nonneg y),
    (G.integral _).symm.trans hq.mass⟩

theorem weak_restore (h : Weak G.base l u q) :
    Weak m l (fun i => G.restore (u i)) (G.restore q) := by
  apply weak_of_bounded
  rintro f hf ⟨C,hC⟩
  have ht := h f (memLp_top_of_bound hf.aestronglyMeasurable C (ae_of_all _ fun y =>
    (Real.norm_eq_abs _).le.trans (hC y)))
  simp only [G.integral,restore,← mul_assoc] at ht
  exact ht

theorem weak_scale (h : Weak m l u q) :
    Weak G.base l (fun i => G.scale (u i)) (G.scale q) := by
  apply weak_of_bounded
  rintro f hf ⟨C,hC⟩
  simp_rw [paired]
  exact h f (memLp_top_of_bound hf.aestronglyMeasurable C (ae_of_all _ fun y =>
    (Real.norm_eq_abs _).le.trans (hC y)))

theorem boltz_scale (p : Y → ℝ) :
    G.restore (boltz (G.scale p)) = fun y => boltz p y - p y * Real.log (G.g y) := by
  funext y
  by_cases hy : p y = 0
  · simp [restore,boltz,scale,hy]
  simp only [restore,boltz,scale,Real.log_div hy (G.positive y).ne',
    ← mul_assoc,mul_div_cancel₀ _ (G.positive y).ne',mul_sub]

theorem action_scale (p w : Y → ℝ) :
    G.restore (fun y => action (G.scale p y) (G.scale w y)) = fun y => action (p y) (w y) := by
  funext y
  have hg := (G.positive y).ne'
  simp only [restore,scale,action,div_pow,div_div_eq_mul_div]
  field_simp

end Weighting

end
end JabinWang.JFA.Split
