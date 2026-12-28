import JabinWang.ShearEntropy
import JabinWang.Proposition1

/-!
# Closed-interval particle solutions from the initial heat integral
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {T σ θ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}
  {κ : KernelDistribution (m+1)}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}

/-- The solution is chosen on the closed interval. The same density
and gradient serve for the particle estimates and comparison with
any regular reference solving the limiting equation. -/
structure Solution (p : State N m → ℝ) (ρ : ℝ → State N m → ℝ) (w : Fin N → Slab N m → E)
    (e : Fin (m+1) → E) (g : Cell m → ℝ) (κ : KernelDistribution (m+1))
    (θ σ T : ℝ) : Prop extends Proposition1Solution p ρ w e (field e g) 0 κ θ σ T where
  current : ParticleCurrent ρ (field e g) T
  uniform : Theorem1 ρ (fun _ _ => 1) e (field e g) 0 κ T θ σ 1
  comparison : ∀ {r : ℝ → Cell (m+1) → ℝ} {S : Set ℝ} {ν c : ℝ},
    0 < ν → ν ≤ σ → 0 < c → TorusReference r T c S → referenceExponent (m+1) ∈ S →
    CompactFluxEquation κ (field e g) r e ν T →
      Theorem1 ρ r e (field e g) 0 κ T ν σ c S

/-- The initial density is given up to null sets. No longitudinal
invariance or divergence-free assumption on the interaction is used. -/
theorem solution_of_admissible (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e) (hp : FiniteEntropyDensity (base N m) p)
    (hi : Admissible p g 1 1) :
    ∃ ρ w, Solution p ρ w e g κ θ σ T := by
  have hg := speed_of_divergence e hF
  have hσ := hθ.trans_le hle
  have hv := (admissible_iff hσ hT hp.nonneg hp.mass hg.integrable).mpr hi
  have hf := (absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite
  let r := hp.integrable.1.mk p
  have he : p =ᵐ[base N m] r := hp.integrable.1.ae_eq_mk
  have hr : Measurable r := hp.integrable.1.stronglyMeasurable_mk.measurable
  have hn : ∀ᵐ x ∂base N m, 0 ≤ r x := by
    filter_upwards [hp.nonneg,he] with x hx he' using hx.trans_eq he'
  have hm : (∫ x, r x ∂base N m) = 1 := (integral_congr_ae he).symm.trans hp.mass
  have hf' : absoluteKL (base N m) r ≠ ⊤ :=
    (densityKL_congr he.symm (ae_eq_refl _)).trans_ne hf
  obtain ⟨q,w,hq,hw,hx⟩ := entropy_of_admissible hT.le hσ e.orthonormal hg hk hd ha
    hr hn hm hf' (hv.congr he)
  obtain ⟨ρ,hae,hρ,⟨B,ht⟩,hc,hl,heq⟩ := selection hN hT hσ e hk hd ha
    hg.measurable hg.integrable hF hw (by rw [hq]; exact hf')
  have hinit : ρ 0 =ᵐ[base N m] p := by
    have h := hae.initial.symm
    rw [hq] at h
    exact h.trans he.symm
  have hs := hρ.proposition1 hN hT hθ hle e hk hd hF hf hinit
    (fun hh _ hst => ht.exchangeable (hx (hh.congr he)) hst) ⟨B,hae.closed ht⟩ hl heq
  have hu : EntropySolution ρ e (field e g) 0 κ σ T := ⟨w,hρ.toCompactEntropySolution⟩
  exact ⟨ρ,w,hs,hc,UniformReference.estimate hN hT hθ hle e hk hd hF hu,
    fun hν hle' hc' hr' hrp hq' =>
      theorem1_compact_of_exponent hN hT hν hle' hc' e hk hd hF hr' hrp hq' hu⟩

end

end Shear

end JabinWang
