import Checks.RepulsionVariance
import Checks.GibbsTheorem
import JabinWang.Theorem1Compact

/-!
# The particle term in Theorem 1 with exactly matched initial laws and diffusivities
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

noncomputable def lowerRate (σ : ℝ) := lowerConstant σ rate (rate/2) (2*rate) 4

noncomputable def upperRate (σ : ℝ) := upperConstant σ rate (2*rate)

theorem lowerRate_pos (hσ : 0 < σ) : 0 < lowerRate σ := by
  have hr := rate_pos
  unfold lowerRate lowerConstant exponent
  positivity

theorem initial_product {e : Fin d → E} {j : Fin d}
    (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 (interaction j) σ σ T) :
    ρ 0 =ᵐ[base N d] productDensity N (fun _ => 1) ∧
    particleKL (torusVolume d) (ρ 0) (fun _ => 1) = 0 := by
  have hi := hp.initial_law
  have hm : ∫ x, ρ 0 x ∂base N d = 1 := (integral_congr_ae hi).trans (by simp)
  have he : ρ 0 =ᵐ[base N d] productDensity N (fun _ => 1) := by
    exact hi.trans (ae_of_all _ fun x => by simp [productDensity])
  exact ⟨he, (particleKL_eq_zero_iff (ae_of_all _ (hp.nonneg 0)) hm
    (ae_of_all _ fun _ => zero_le_one) (by simp)).mpr he⟩

theorem comparison (j : Fin d) (hT : 0 < T) (σ : ℝ)
    (e : OrthonormalBasis (Fin d) ℝ E) :
    let r := fun (_ : ℝ) (_ : Cell d) => (1 : ℝ)
    NegSobolev (interaction j) ∧ NegSobolev (kernelDiv (interaction j)) ∧
    TorusReference r T 1 ∧ CompactFluxEquation (interaction j) 0 r e σ T := by
  obtain ⟨hk,hd⟩ := (repulsive_pair j).membership
  have hr := uniform_reference d T
  have hf := uniform_torusFlux hk (zero_field e) σ T
  exact ⟨hk,hd,hr,(hf.interior.spaceTime hT le_rfl hr (referenceExponent_mem d)
    hk hd e.orthonormal (zero_field e)).compact⟩

/-- Every solution supplied by Proposition 1 has two-sided bounds,
with constants independent of N, the dimension and the time horizon. -/
theorem entropy (hN : 1 < N) (hσ : 0 < σ) {e : Fin d → E} (he : Orthonormal ℝ e)
    {j : Fin d} (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 (interaction j) σ σ T)
    (hs : s ∈ Icc 0 T) :
    let H := particleKL (torusVolume d) (ρ s) (fun _ => 1)
    ENNReal.ofReal (lowerRate σ * (min s 1)^2 / N) ≤ H ∧
    H ≤ ENNReal.ofReal (upperRate σ * (min s 1)^2 / N) := by
  obtain ⟨_,h⟩ := mode hN j
  exact h.particle_bounds he hσ hp (zero_lt_one.trans hN) hs

end Checks.Repulsion

end JabinWang
