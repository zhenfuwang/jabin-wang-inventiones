import JabinWang.EntropyExponentialDual
import JabinWang.ShearPairCost

/-!
# Exponential integrability of the transversal potential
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

open EntropyTests

variable {a b : ℝ}

/-- Integrability of one positive exponential of the potential. This
depends only on the transverse speed. -/
def ExponentialCost (g : Cell m → ℝ) : Prop :=
  HasExponentialMoment (torusVolume m) (cost g)

theorem ExponentialCost.finite (h : ExponentialCost g) (hi : Integrable g (torusVolume m))
    (hp : FiniteEntropyDensity (base N m) p) : FiniteCost p g := by
  intro i
  have ht := HasExponentialMoment.transfer h (observe_preserving m i)
  exact ht.integrable ((cost_measurable hi).comp (observe i).continuous.measurable)
    (fun _ => cost_nonneg _ _) hp

theorem ExponentialCost.bound (h : ExponentialCost g) (hi : Integrable g (torusVolume m)) :
    ∃ t L : ℝ, 0 < t ∧ ∀ {N : ℕ} {p : State N m → ℝ},
      FiniteEntropyDensity (base N m) p → ∀ i,
        (∫ x, p x * cost g (observe i x) ∂base N m) ≤
          ((absoluteKL (base N m) p).toReal + L) / t := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨t,log (∫ y, exp (t * cost g y) ∂torusVolume m),ht,?_⟩
  intro N p hp i
  have hm := cost_measurable hi
  have hu := observe_preserving m i
  have hv : Integrable (fun x => exp (t * cost g (observe i x))) (base N m) :=
    hu.integrable_comp_of_integrable he
  have hb := expectation_bound (hm.comp hu.measurable) (fun _ => cost_nonneg _ _) ht hv hp
  rw [← integral_preserving hu (show Measurable (fun y => exp (t * cost g y)) from
    (measurable_const.mul hm).exp)]
  exact hb

theorem exponential_cost_iff (hm : 1 < m) (hi : Integrable g (torusVolume m)) :
    ExponentialCost g ↔ ∀ u, FiniteEntropyDensity (torusVolume m) u →
      Integrable (fun y => u y * cost g y) (torusVolume m) :=
  exponential_iff (cost_measurable hi) (cost_nonneg g) (cost_integrable hm hi)

theorem exceptional_cost (hm : 1 < m) (hi : Integrable g (torusVolume m))
    (h : ¬ ExponentialCost g) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ u : Cell m → ℝ, Measurable u ∧ (∀ y, (1+a)⁻¹ ≤ u y) ∧
      FiniteEntropyDensity (torusVolume m) u ∧
      absoluteKL (torusVolume m) u ≤ ENNReal.ofReal (4*a) ∧
      ¬ Integrable (fun y => u y * cost g y) (torusVolume m) :=
  exceptional_density (cost_measurable hi) (cost_nonneg g) (cost_integrable hm hi) ha ha'
    fun t ht he => h ⟨t,ht,he⟩

end Shear

end

end JabinWang
