import JabinWang.InviscidComparison
import JabinWang.Remark6

/-!
# The three comparison rates at every time

Every bound is written solely in terms of the selected densities.
Their initial entropy agrees with that of the original laws.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Real
open scoped ENNReal

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {r v : ℝ → Cell d → ℝ} {t M R σ τ G : ℝ}

def ClosedLinear (q : ℝ → (Fin N → Cell d) → ℝ) (v : ℝ → Cell d → ℝ)
    (M R σ τ t : ℝ) : Prop :=
  let H s := particleKL (torusVolume d) (q s) (v s)
  ∀ s ∈ Icc 0 t, H s ≤ ENNReal.ofReal (exp (M * R * s)) *
    (H 0 + 1 / N + ENNReal.ofReal (M * (1 + R * s) * |σ - τ|))

def ClosedQuadratic (q : ℝ → (Fin N → Cell d) → ℝ) (v : ℝ → Cell d → ℝ)
    (M R σ τ G t : ℝ) : Prop :=
  let H s := particleKL (torusVolume d) (q s) (v s)
  ∀ s ∈ Icc 0 t, H s + 1 / N ≤ ENNReal.ofReal (exp (M * R * s)) *
    (H 0 + 1 / N + ENNReal.ofReal (mismatch σ τ * G ^ 2 * s))

def ClosedEqual (q : ℝ → (Fin N → Cell d) → ℝ) (v : ℝ → Cell d → ℝ)
    (M R t : ℝ) : Prop :=
  let H s := particleKL (torusVolume d) (q s) (v s)
  ∀ s ∈ Icc 0 t, H s + 1 / N ≤ ENNReal.ofReal (exp (M * R * s)) * (H 0 + 1 / N)

namespace Comparison

theorem exponential (h : Comparison ρ q r v t)
    (a : ℝ) {δ : ℝ≥0∞} (hδ : δ ≠ ∞) {g : ℝ → ℝ≥0∞} (hg : Continuous g)
    (ha : ∀ᵐ s ∂volume.restrict (Icc 0 t), particleKL (torusVolume d) (ρ s) (r s) + δ ≤
      ENNReal.ofReal (exp (a * s)) * (particleKL (torusVolume d) (ρ 0) (r 0) + 1 / N + g s)) :
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) + δ ≤
      ENNReal.ofReal (exp (a * s)) * (particleKL (torusVolume d) (q 0) (v 0) + 1 / N + g s) := by
  rw [h.initial]
  apply h.transfer hδ _ ha
  exact ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id).rexp).ennreal_mul
    (continuous_const.add hg)
    (fun _ => Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    (fun _ => Or.inr ENNReal.ofReal_ne_top)).continuousOn

theorem linear (h : Comparison ρ q r v t) (ha : LinearEstimate ρ r M R σ τ t) :
    ClosedLinear q v M R σ τ t := by
  simpa only [ClosedLinear, add_zero] using h.exponential (M * R) ENNReal.zero_ne_top
    (g := fun s => ENNReal.ofReal (M * (1 + R * s) * |σ - τ|))
    (ENNReal.continuous_ofReal.comp (by fun_prop)) (by simpa only [add_zero] using ha)

theorem quadratic (h : Comparison ρ q r v t) (hN : 0 < N) (ha : Estimate ρ r M R σ τ G t) :
    ClosedQuadratic q v M R σ τ G t :=
  h.exponential (M * R) (ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr hN.ne'))
    (g := fun s => ENNReal.ofReal (mismatch σ τ * G ^ 2 * s))
    (ENNReal.continuous_ofReal.comp (by fun_prop)) ha

theorem equal (h : Comparison ρ q r v t) (hN : 0 < N) (ha : EqualEstimate ρ r M R t) :
    ClosedEqual q v M R t := by
  simpa only [ClosedEqual, add_zero] using h.exponential (M * R)
    (ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr hN.ne'))
    (g := fun _ => 0) continuous_const (by simpa only [add_zero] using ha)

end Comparison

theorem ClosedQuadratic.cancel (h : ClosedQuadratic q v M R σ σ G t) :
    ClosedEqual q v M R t := by
  simpa [ClosedQuadratic, ClosedEqual, mismatch] using h

end JabinWang.Inviscid
