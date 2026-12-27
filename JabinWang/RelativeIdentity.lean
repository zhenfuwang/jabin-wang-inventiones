import JabinWang.RelativeTests
import JabinWang.FluxParts

/-!
# Exact spatial balance for two equations with a common external drift
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc)
open scoped ENNReal Topology

namespace RelativeFlow

variable {d : ℕ} {c b C G τ σ K L : ℝ} {p q f g A B : Cell d → ℝ}
  {P Q V W : Fin d → Cell d → ℝ}

noncomputable def flux (p : Cell d → ℝ) (P V : Fin d → Cell d → ℝ) (τ : ℝ)
    (j : Fin d) (x : Cell d) : ℝ := τ * P j x - p x * V j x

/-- Fick's flux, with the sign chosen so its divergence is the time source. -/
theorem State.flux_divergence (hp : State p P c C) (hv : Divergence V f)
    (ha : Integrable A (torusVolume d))
    (he : ∀ φ, PeriodicTest φ →
      cellFluxAction p V τ φ = ∫ x, A x * φ x ∂torusVolume d) :
    Divergence (flux p P V τ) A := by
  have hi (j : Fin d) : Integrable (fun x => p x * V j x) (torusVolume d) := by
    simpa only [mul_comm] using hp.value.weighted (hv.vector j)
  refine ⟨fun j => ((hp.integrable_grad j).const_mul τ).sub (hi j),ha,?_⟩
  intro φ hφ
  rw [← he φ hφ, cellFluxAction, ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have h := hp.weak j _ (hφ.partial j)
  have h' := (hφ.partial j).integrable_mul_right (hp.integrable_grad j)
  simp only [flux, sub_mul, mul_assoc τ, integral_sub (h'.const_mul τ)
    ((hφ.partial j).integrable_mul_right (hi j)), integral_const_mul, h]
  ring

/-- The three surviving terms in a single coordinate. -/
noncomputable def production (p q : Cell d → ℝ) (P Q V W : Fin d → Cell d → ℝ)
    (τ σ : ℝ) (j : Fin d) (x : Cell d) : ℝ :=
  -τ * (p x * gap p q P Q j x ^ 2) +
    (σ - τ) * (p x * (score q Q j x * gap p q P Q j x)) -
    (V j x - W j x) * ((p x - q x) * score q Q j x)

private theorem local_cancellation (hp : State p P c C) (hq : State q Q b G)
    (τ σ : ℝ) (V W : Fin d → Cell d → ℝ) (j : Fin d) (x : Cell d) :
    production p q P Q V W τ σ j x =
      -(flux p P V τ j x * gap p q P Q j x +
        flux q Q W σ j x * -(p x / q x * gap p q P Q j x) +
        (V j x - W j x) * (P j x - Q j x)) := by
  have h := (hp.pos x).ne'
  have h' := (hq.pos x).ne'
  unfold production flux gap score
  field_simp
  ring

/-- Relative entropy identity on one admissible time slice. Only
differences of velocities and divergences enter the right hand side. -/
theorem identity (hp : State p P c C) (hq : State q Q b G)
    (hv : Divergence V f) (hw : Divergence W g)
    (ha : Divergence (flux p P V τ) A) (hb : Divergence (flux q Q W σ) B) :
    (∫ x, rate p q A B x ∂torusVolume d) =
      (∑ j, ∫ x, production p q P Q V W τ σ j x ∂torusVolume d) -
      ∫ x, (f x - g x) * (p x - q x) ∂torusVolume d := by
  have h₁ := hp.log_ratio_test hq
  have h₂ := hp.complement_test hq
  have h₃ := hp.test.sub hq.test
  have hd := hv.sub hw
  have he (j : Fin d) : (∫ x, production p q P Q V W τ σ j x ∂torusVolume d) =
      -((∫ x, flux p P V τ j x * gap p q P Q j x ∂torusVolume d) +
        (∫ x, flux q Q W σ j x * -(p x / q x * gap p q P Q j x) ∂torusVolume d) +
        ∫ x, (V j x - W j x) * (P j x - Q j x) ∂torusVolume d) := by
    have hi := (h₁.grad j).weighted (ha.vector j)
    have hj := (h₂.grad j).weighted (hb.vector j)
    have hk := (h₃.grad j).weighted (hd.vector j)
    simp_rw [local_cancellation hp hq τ σ V W j, integral_neg,
      integral_add (hi.add'' hj) hk, integral_add hi hj]
  unfold rate
  rw [integral_add (h₁.value.weighted ha.scalar) (h₂.value.weighted hb.scalar),
    h₁.pair ha,h₂.pair hb,h₃.pair hd]
  simp only [he, sum_neg_distrib, sum_add_distrib]
  ring

end RelativeFlow

end JabinWang
