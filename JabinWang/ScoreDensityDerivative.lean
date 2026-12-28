import JabinWang.ScoreLogBound
import JabinWang.ScoreExponential

/-!
# Deriving a bounded density gradient from the two weighted moment conditions
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

/-- Transfer the derivative of the exponential back to the input
density, including arbitrary changes on periodic null sets. -/
theorem recover_score_product (hw : TorusW11 (fun x => Real.log (p x)) s)
    (hM : 0 ≤ M) (hs : ∀ j x, |s j x| ≤ M)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic p (fun i => (a i : ℝ)))
    (hl : ∀ᵐ x ∂volume, 0 < p x) :
    TorusW11 p (fun j x => p x * s j x) := by
  have he : (fun x => Real.exp (Real.log (p x))) =ᵐ[volume] p :=
    hl.mono fun _ hx => Real.exp_log hx
  exact (exp_weak_product hw hM hs).congr_ae he hp (fun j => he.mul (ae_eq_refl _))
    (fun j a x => congrArg₂ (· * ·) (hp a x) (hw.periodic_grad j a x))

theorem LogHessianSlice.first_order (hh : LogHessianSlice p M)
    (hM : 0 ≤ M) (hc : 0 < c) (hp : ∀ a : Fin d → ℤ,
      Function.Periodic p (fun i => (a i : ℝ)))
    (hl : ∀ᵐ x ∂volume, p x ∈ Icc c B) :
    W1Slice p B (B * momentScoreBound d c M) := by
  obtain ⟨s,hs,_,hb⟩ := hh.gradient_bound hM hc
    (ae_restrict_of_ae (hl.mono fun _ hx => hx.1))
  have hu := recover_score_product hs (momentScoreBound_nonneg d c hM) hb hp
    (hl.mono fun _ hx => hc.trans_le hx.1)
  have hB : ∀ᵐ x ∂torusVolume d, |p x| ≤ B := ae_restrict_of_ae <|
    hl.mono fun _ hx => (abs_of_pos (hc.trans_le hx.1)).le.trans hx.2
  refine ⟨hB,_,hu,fun j => ?_⟩
  filter_upwards [hB] with x hx
  rw [abs_mul]
  exact mul_le_mul hx (hb j x) (abs_nonneg _) ((abs_nonneg _).trans hx)

def momentDerivative (d : ℕ) (G M : ℝ) :=
  densityCeiling d G * momentScoreBound d (densityFloor d G) M

theorem momentDerivative_nonneg (d : ℕ) (hG : 0 ≤ G) (hM : 0 ≤ M) :
    0 ≤ momentDerivative d G M :=
  mul_nonneg (densityCeiling_nonneg d hG) (momentScoreBound_nonneg d _ hM)

theorem WeightedScoreSlice.first_order (hg : WeightedScoreSlice p G)
    (hh : LogHessianSlice p M) (hp : Measurable p)
    (h0 : ∀ᵐ x ∂torusVolume d, 0 ≤ p x) (hm : (∫ x, p x ∂torusVolume d) = 1)
    (hG : 0 ≤ G) (hM : 0 ≤ M) :
    W1Slice p (densityCeiling d G) (momentDerivative d G M) :=
  hh.first_order hM (densityFloor_pos d G) hg.choose_spec.1.periodic
    (hg.density_range hp h0 hm hG)

end
end Inviscid
end JabinWang
