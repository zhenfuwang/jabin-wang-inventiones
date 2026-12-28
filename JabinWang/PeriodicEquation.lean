import JabinWang.JointConvolution
import JabinWang.JointLimit

/-!
# The weak Fokker–Planck equation with smooth periodic drift
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

/-- Divergence in all particle coordinates. -/
noncomputable def divergence (b : Axis N d → Config N d → ℝ) (x : Config N d) : ℝ :=
  ∑ a, grad a (b a) x

noncomputable def transport (b : Axis N d → Config N d → ℝ) (φ : Config N d → ℝ)
    (x : Config N d) : ℝ := ∑ a, b a x * grad a φ x

noncomputable def generator (b : Axis N d → Config N d → ℝ) (σ : ℝ) (φ : Config N d → ℝ)
    (x : Config N d) : ℝ := σ * jointLaplacian φ x + transport b φ x

theorem lap_sum (φ : Config N d → ℝ) :
    jointLaplacian φ = fun x => ∑ a : Axis N d, grad a (grad a φ) x := by
  funext x
  rw [Fintype.sum_prod_type]
  rfl

theorem lap_test (hf : JointPeriodicTest φ) : JointPeriodicTest (jointLaplacian φ) := by
  rw [lap_sum]
  exact JointPeriodicTest.sum fun a => grad_test (grad_test hf a) a

theorem divergence_test (hb : ∀ a, JointPeriodicTest (b a)) :
    JointPeriodicTest (divergence b) :=
  JointPeriodicTest.sum fun a => grad_test (hb a) a

theorem transport_test (hb : ∀ a, JointPeriodicTest (b a)) (hf : JointPeriodicTest φ) :
    JointPeriodicTest (transport b φ) :=
  JointPeriodicTest.sum fun a => (hb a).mul (grad_test hf a)

theorem generator_test (hb : ∀ a, JointPeriodicTest (b a)) (σ : ℝ) (hf : JointPeriodicTest φ) :
    JointPeriodicTest (generator b σ φ) :=
  ((JointPeriodicTest.const σ).mul (lap_test hf)).add (transport_test hb hf)

/-- The equation for a single time-independent observable. -/
def BalanceOn (ρ : ℝ → Config N d → ℝ) (b : Axis N d → Config N d → ℝ)
    (σ T : ℝ) (φ : Config N d → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T,
    (∫ x, ρ t x * φ x ∂base N d) = (∫ x, ρ 0 x * φ x ∂base N d) +
      ∫ s in (0 : ℝ)..t, ∫ x, ρ s x * generator b σ φ x ∂base N d

theorem BalanceOn.derivative (h : BalanceOn ρ b σ T φ) (hc' : JointTraceContinuous ρ T)
    (hb : ∀ a, JointPeriodicTest (b a)) (hf : JointPeriodicTest φ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, ρ s x * φ x ∂base N d)
      (∫ x, ρ t x * generator b σ φ x ∂base N d) t := by
  have hc := hc' _ (generator_test hb σ hf)
  have ha := Icc_mem_nhds ht.1 ht.2
  have hi := (hc.mono (show uIcc 0 t ⊆ Icc 0 T by
    rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
      (μ := volume)
  have hm := (hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter (μ := volume)
    isOpen_Ioo t ht
  have hd := intervalIntegral.integral_hasDerivAt_right hi hm (hc.continuousAt ha)
  exact (hd.const_add (∫ x, ρ 0 x * φ x ∂base N d)).congr_of_eventuallyEq
    (eventually_mem_set.mpr ha |>.mono fun s hs => h s hs)

/-- A narrowly continuous probability law tested against spatially
smooth periodic functions on every prefix. No spatial regularity
of its density and no pointwise time derivative are assumed. -/
structure Equation (ρ : ℝ → Config N d → ℝ) (b : Axis N d → Config N d → ℝ)
    (σ T : ℝ) : Prop where
  smooth : ∀ a, JointPeriodicTest (b a)
  measurable : ∀ t ∈ Icc 0 T, Measurable (ρ t)
  nonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ ρ t x
  mass : ∀ t ∈ Icc 0 T, (∫ x, ρ t x ∂base N d) = 1
  trace : JointTraceContinuous ρ T
  balance : ∀ φ, JointPeriodicTest φ → BalanceOn ρ b σ T φ

namespace Equation

variable (h : Equation ρ b σ T)
include h

theorem integrable (ht : t ∈ Icc 0 T) : Integrable (ρ t) (base N d) :=
  integrable_of_integral_eq_one (h.mass t ht)

theorem derivative (hf : JointPeriodicTest φ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, ρ s x * φ x ∂base N d)
      (∫ x, ρ t x * generator b σ φ x ∂base N d) t := by
  exact (h.balance _ hf).derivative h.trace h.smooth hf ht

end Equation

end PeriodicFlow

end JabinWang
