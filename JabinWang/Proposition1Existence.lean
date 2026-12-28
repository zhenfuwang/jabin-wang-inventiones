import JabinWang.ExistenceDistribution
import JabinWang.ExistenceEnergy
import JabinWang.ExistenceEquation
import JabinWang.CompactEntropy

/-!
# Proposition 1, existence of an entropy solution

The initial entropy is finite. The unit volume convention makes a
strictly negative initial entropy impossible. The construction works
directly for distributions with bounded potentials. There is no
regularization assumption on the solution or the interactions.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ}

namespace Existence

theorem System.Evolution.solution {L : System d E} {P : Initial N d} {v : Population N d T}
    (h : L.Evolution P T v) :
    CompactEntropySolution (density P v) (L.vector v) L.e L.F L.f L.κ L.σ T :=
  ⟨h.probability, h.compact_equation, L.distribution_gradient P h.gradient,
    ae_of_all _ fun _ i => (L.vector_measurable v i).aestronglyMeasurable, h.dissipation⟩

end Existence

/-- Starting from any measurable probability density of finite entropy,
construct a Definition 2 solution with exactly this initial value. -/
theorem proposition1_exists_of_multiplier (hT : 0 ≤ T) (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hp : Measurable p) (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ : ℝ → (Fin N → Cell d) → ℝ, ρ 0 = p ∧ EntropySolution ρ e F f κ σN T := by
  obtain ⟨W,U,hs⟩ := kernel_decomposition hk hd
  let L : Existence.System d E := ⟨σN,hσ,e,he,F,f,hb,hF,κ,W,U,_,hs⟩
  let P : Existence.Initial N d := ⟨p,hp,hn,hm,h₀⟩
  obtain ⟨v,hv⟩ := L.exists_evolution P hT
  exact ⟨Existence.density P v, Existence.density_initial P v, L.vector v, hv.solution⟩

theorem proposition1_exists (hT : 0 ≤ T) (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hp : Measurable p) (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ : ℝ → (Fin N → Cell d) → ℝ, ρ 0 = p ∧ EntropySolution ρ e F f κ σN T :=
  proposition1_exists_of_multiplier hT hσ he hk hd hF (FieldMultiplier.of_top e hb) hp hn hm h₀

end JabinWang
