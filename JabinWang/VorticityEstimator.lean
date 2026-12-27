import JabinWang.SignedVorticity
import JabinWang.EmpiricalChaos

/-!
# Undoing the density normalization in empirical vorticity estimates
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Filter Set Inviscid
open scoped Topology ContDiff

noncomputable section

variable {r : ℝ → Cell 2 → ℝ} {T σ Γ c M s : ℝ} {φ : ℝ × Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {N : ℕ} {a b : ℝ} {v : ℝ → Cell 2 → ℝ} {ψ : Cell 2 → ℝ}

/-- The signed vorticity associated with the selected density. -/
def restore (a b : ℝ) (v : ℝ → Cell 2 → ℝ) (s : ℝ) (x : Cell 2) := (v s x - b) / a

/-- Evaluate the empirical vorticity on a test, subtracting the known
uniform background before dividing by the density scale. -/
def estimate (a b : ℝ) (ψ : Cell 2 → ℝ) (x : Fin N → Cell 2) :=
  ((∫ y, ψ y ∂empiricalLaw x) - b * ∫ y, ψ y ∂torusVolume 2) / a

def vorticityMSE (a b : ℝ) (p : (Fin N → Cell 2) → ℝ) (w ψ : Cell 2 → ℝ) :=
  ∫ x, p x * (estimate a b ψ x - ∫ y, w y * ψ y ∂torusVolume 2) ^ 2
    ∂Measure.pi fun _ => torusVolume 2

theorem restore_version (ha : 0 < a) (hv : ReferenceVersion (affine a b r) v T a) :
    ContinuousOn (Function.uncurry (restore a b v)) (Icc 0 T ×ˢ univ) ∧
    restore a b v 0 =ᵐ[volume] r 0 ∧
    (∀ᵐ q ∂volume.restrict (Icc 0 T), restore a b v q =ᵐ[volume] r q) := by
  have he (q : ℝ) (h : v q =ᵐ[volume] affine a b r q) : restore a b v q =ᵐ[volume] r q := by
    filter_upwards [h] with x hx
    rw [restore, hx, affine, add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']
  exact ⟨(hv.continuous.sub continuousOn_const).div_const a, he 0 hv.initial,
    hv.agree.mono he⟩

theorem restored_test (hv : TraceReference v T c) (hs : s ∈ Icc 0 T)
    (hψ : Measurable ψ) (hb : ∀ x, |ψ x| ≤ 1) (b : ℝ) :
    (∫ y, restore a b v s y * ψ y ∂torusVolume 2) =
      ((∫ y, ψ y ∂lawOfDensity (torusVolume 2) (v s)) - b * ∫ y, ψ y ∂torusVolume 2) / a := by
  have hi := integrable_of_integral_eq_one (hv.density s hs).2
  have ht : Integrable ψ (torusVolume 2) :=
    Integrable.of_bound hψ.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hp : Integrable (fun y => v s y * ψ y) (torusVolume 2) := by
    simpa only [mul_comm] using hi.bdd_mul hψ.aestronglyMeasurable ⟨1,hb⟩
  rw [lawOfDensity, integral_withDensity_eq_integral_toReal_smul
    (hv.measurable hs).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [restore, div_mul_eq_mul_div, sub_mul, integral_div,
    integral_sub hp (ht.const_mul b), integral_const_mul,
    fun y => ENNReal.toReal_ofReal (hv.pos hs y).le, smul_eq_mul]

theorem vorticityMSE_eq (p : (Fin N → Cell 2) → ℝ) (hv : TraceReference v T c)
    (hs : s ∈ Icc 0 T) (hψ : Measurable ψ) (hb : ∀ x, |ψ x| ≤ 1) (b : ℝ) :
    vorticityMSE a b p (restore a b v s) ψ =
      empiricalMSE (torusVolume 2) p (v s) ψ / a ^ 2 := by
  unfold vorticityMSE empiricalMSE
  simp only [estimate, restored_test (a := a) hv hs hψ hb b, empiricalGap, ← sub_div,
    sub_sub_sub_cancel_right, div_pow, ← mul_div_assoc, integral_div]

end

end SquareGreen

end JabinWang
