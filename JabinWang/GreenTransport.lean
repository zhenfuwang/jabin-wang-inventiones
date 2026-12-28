import JabinWang.GreenTransportTests
import JabinWang.ShearVisitBall

/-!
# Abstract inequalities for transverse occupation measures
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

/-- Two consequences of the weak equation. The initial measure is ν
and μ records the time spent in each region. B bounds transport and
the temporal cutoff term, while T bounds the mass of μ. -/
structure Transport (ν μ : Measure (Cell m)) (σ B T : ℝ) : Prop where
  mass : μ.real univ ≤ T
  forward : ∀ u, PeriodicTest u → (∀ y, 0 ≤ u y) →
    (∫ y, lower σ B u y ∂μ) ≤ ∫ y, u y ∂ν
  backward : ∀ u, PeriodicTest u → (∀ y, 0 ≤ u y) →
    (∫ y, u y ∂ν) ≤ ∫ y, upper σ B u y ∂μ

theorem slope_shift (c : Cell m) (u : Cell m → ℝ) (y : Cell m) :
    slope (fun x => u (x + c)) y = slope u (y + c) := by
  simp only [slope,cellPartial_shift]

theorem Transport.shift (h : Transport ν μ σ B T) (hu : PeriodicTest u)
    (hn : ∀ y, 0 ≤ u y) (c : Cell m) :
    (∫ y, lower σ B u (y+c) ∂μ) ≤ (∫ y, u (y+c) ∂ν) ∧
    (∫ y, u (y+c) ∂ν) ≤ (∫ y, upper σ B u (y+c) ∂μ) := by
  constructor
  · simpa only [lower,lap_shift,slope_shift] using h.forward _ (hu.shift c) (fun _ => hn _)
  simpa only [upper,lap_shift,slope_shift] using h.backward _ (hu.shift c) (fun _ => hn _)

theorem test_integrable (μ : Measure (Cell m)) [IsFiniteMeasure μ] (hu : PeriodicTest u) :
    Integrable u μ := by
  obtain ⟨M,hM⟩ := hu.bounded
  exact Integrable.of_bound hu.1.continuous.aestronglyMeasurable M (ae_of_all _ hM)

theorem slope_integrable (μ : Measure (Cell m)) [IsFiniteMeasure μ] (hu : PeriodicTest u) :
    Integrable (slope u) μ :=
  integrable_finset_sum _ fun j _ => (test_integrable μ (hu.partial j)).abs

theorem lap_integrable (μ : Measure (Cell m)) [IsFiniteMeasure μ] (hu : PeriodicTest u) :
    Integrable (lap u) μ :=
  integrable_finset_sum _ fun j _ => test_integrable μ ((hu.partial j).partial j)

theorem lower_integrable (μ : Measure (Cell m)) [IsFiniteMeasure μ] (σ B : ℝ)
    (hu : PeriodicTest u) (c : Cell m) : Integrable (fun y => lower σ B u (y+c)) μ := by
  have h := ((lap_integrable μ (hu.shift c)).neg.const_mul σ).sub
    ((slope_integrable μ (hu.shift c)).const_mul B)
  simpa only [lower,lap_shift,slope_shift,Pi.neg_apply,Pi.sub_apply] using h

theorem upper_integrable (μ : Measure (Cell m)) [IsFiniteMeasure μ] (σ B : ℝ)
    (hu : PeriodicTest u) (c : Cell m) : Integrable (fun y => upper σ B u (y+c)) μ := by
  have h := ((lap_integrable μ (hu.shift c)).abs.const_mul σ).add
    (((slope_integrable μ (hu.shift c)).add (test_integrable μ (hu.shift c))).const_mul B)
  simpa only [upper,lap_shift,slope_shift,Pi.add_apply] using h

end Shear.Green

end

end JabinWang
