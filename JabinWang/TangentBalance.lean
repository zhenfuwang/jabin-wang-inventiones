import JabinWang.IntegralBalance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating endpoint tangent bounds along two absolutely continuous paths
-/

namespace JabinWang
open MeasureTheory Set Filter Real
open scoped Topology

namespace IntegralBalance

variable {f g a b L R H : ℝ → ℝ} {T : ℝ}

theorem continuous (hf : IntegralBalance f a T) (ht : 0 ≤ T) :
    ContinuousOn f (Icc 0 T) := by
  simpa [uIcc_of_le ht] using (hf.ac ht).continuousOn

private theorem segment {x y : ℝ} (ha : IntervalIntegrable a volume 0 T)
    (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) : IntervalIntegrable a volume x y :=
  ha.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))

/-- A uniform local integral bound extends to any length by subdivision. -/
private theorem extend (ha : IntervalIntegrable a volume 0 T) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x ≤ y → y - x < δ →
      H y - H x ≤ ∫ s in x..y, a s) (t : ℝ) (ht : t ∈ Icc 0 T) :
    H t - H 0 ≤ ∫ s in (0 : ℝ)..t, a s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / (δ/2))
  have he := (div_lt_iff₀ (half_pos hδ)).mp hn
  clear hn
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at he
    exact (he.not_ge ht.1).elim
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at he
    by_cases h₀ : t < δ
    · exact h 0 (left_mem_Icc.mpr (ht.1.trans ht.2)) t ht ht.1 (by simpa)
    let x := t - δ/2
    have hx : x ∈ Icc 0 T := ⟨by unfold x; linarith, by unfold x; linarith [ht.2]⟩
    have h₁ := ih x hx (by unfold x; linarith)
    have h₂ := h x hx t ht (by unfold x; linarith) (by unfold x; linarith)
    have hz := left_mem_Icc.mpr (ht.1.trans ht.2)
    rw [← intervalIntegral.integral_interval_sub_left (segment ha hz ht)
      (segment ha hz hx)] at h₂
    linarith

private theorem term {x z w ε : ℝ} (h : dist z w < ε) :
    x * z ≤ x * w + |x| * ε := by
  rw [Real.dist_eq] at h
  have he := (le_abs_self (x * (z - w))).trans
    ((abs_mul x (z - w)).le.trans (mul_le_mul_of_nonneg_left h.le (abs_nonneg _)))
  linarith

private theorem tangent_le (hf : IntegralBalance f a T) (hg : IntegralBalance g b T)
    (hL : ContinuousOn L (Icc 0 T)) (hR : ContinuousOn R (Icc 0 T))
    (h : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x ≤ y → ∃ z ∈ Icc x y,
      H y - H x ≤ (f y - f x) * L z + (g y - g x) * R z)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    H t - H 0 ≤ ∫ s in (0 : ℝ)..t, a s * L s + b s * R s := by
  have hT := ht.1.trans ht.2
  let P (s : ℝ) := a s * L s + b s * R s
  let V (s : ℝ) := |a s| + |b s|
  have hp : IntervalIntegrable P volume 0 T :=
    (hf.integrable.mul_continuousOn (by rw [uIcc_of_le hT]; exact hL)).add
      (hg.integrable.mul_continuousOn (by rw [uIcc_of_le hT]; exact hR))
  have hv : IntervalIntegrable V volume 0 T := hf.integrable.abs.add hg.integrable.abs
  have htend : Tendsto (fun ε : ℝ => (∫ s in (0 : ℝ)..t, P s) +
      (∫ s in (0 : ℝ)..t, V s) * ε) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, P s)) := by
    simpa using (tendsto_const_nhds (x := ∫ s in (0 : ℝ)..t, P s)).add
      ((tendsto_const_nhds (x := ∫ s in (0 : ℝ)..t, V s)).mul
        (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds))
  apply ge_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ,hd,hl⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hL) ε hε
  obtain ⟨δ',hd',hr⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hR) ε hε
  have hz := left_mem_Icc.mpr hT
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
    (segment hp hz ht) ((segment hv hz ht).mul_const ε)]
  have hi := hp.add (hv.mul_const ε)
  refine extend hi (lt_min hd hd') ?_ t ht
  intro x hx y hy hxy hdxy
  obtain ⟨z,hz',hbound⟩ := h x hx y hy hxy
  have hi' := (segment hf.integrable hx hy).mul_const (L z)
  have hj' := (segment hg.integrable hx hy).mul_const (R z)
  rw [hf.sub hy hx, hg.sub hy hx, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add hi' hj'] at hbound
  refine hbound.trans (intervalIntegral.integral_mono_on hxy (hi'.add hj')
    (segment hi hx hy) ?_)
  intro s hs
  have hsub := Icc_subset_Icc hx.1 hy.2
  have hdist : dist z s < min δ δ' := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz'.1,hz'.2,hs.1,hs.2]
  have ha := term (x := a s) (hl z (hsub hz') s (hsub hs) (lt_min_iff.mp hdist).1)
  have hb := term (x := b s) (hr z (hsub hz') s (hsub hs) (lt_min_iff.mp hdist).2)
  dsimp [P,V]
  linarith

/-- Convex chain rule in primitive form. The tangent inequality only has
to hold between pairs on the actual path. No separate absolute continuity
hypothesis on the resulting functional is needed. -/
theorem tangent (hf : IntegralBalance f a T) (hg : IntegralBalance g b T) (ht : 0 ≤ T)
    (hL : ContinuousOn L (Icc 0 T)) (hR : ContinuousOn R (Icc 0 T))
    (h : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
      H y - H x ≤ (f y - f x) * L y + (g y - g x) * R y) :
    IntegralBalance H (fun s => a s * L s + b s * R s) T := by
  refine ⟨(hf.integrable.mul_continuousOn (by rwa [uIcc_of_le ht])).add
    (hg.integrable.mul_continuousOn (by rwa [uIcc_of_le ht])), fun t hst => ?_⟩
  refine le_antisymm (tangent_le hf hg hL hR (fun x hx y hy hxy =>
    ⟨y,right_mem_Icc.mpr hxy,h x hx y hy⟩) t hst) ?_
  have hn := tangent_le (H := fun s => - H s) hf hg hL.neg hR.neg (by
    intro x hx y hy hxy
    refine ⟨x,left_mem_Icc.mpr hxy,?_⟩
    linarith [h y hy x hx]) t hst
  simp only [mul_neg, ← neg_add, intervalIntegral.integral_neg] at hn
  linarith

private theorem entropy_tangent {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) :
    z * log (z / w) + w - z - (x * log (x / y) + y - x) ≤
      (z - x) * log (z / w) + (w - y) * (1 - z / w) := by
  have hu := div_pos hz hw
  have hv := div_pos hx hy
  have h := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hu hv)) hx.le
  rw [log_div hu.ne' hv.ne', mul_sub, mul_sub,
    show x * (z / w / (x / y)) = y * (z / w) by field_simp] at h
  have h' : w * (z / w) = z := mul_div_cancel₀ _ hw.ne'
  linarith

/-- Time derivative of scalar relative entropy, including the linear
mass correction. Both densities may vary with time. -/
theorem relative (hf : IntegralBalance f a T) (hg : IntegralBalance g b T) (ht : 0 ≤ T)
    (hp : ∀ s ∈ Icc 0 T, 0 < f s) (hq : ∀ s ∈ Icc 0 T, 0 < g s) :
    IntegralBalance (fun s => f s * log (f s / g s) + g s - f s)
      (fun s => a s * log (f s / g s) + b s * (1 - f s / g s)) T := by
  have hc := (hf.continuous ht).div (hg.continuous ht) (fun s hs => (hq s hs).ne')
  exact tangent hf hg ht
    (hc.log fun s hs => (div_pos (hp s hs) (hq s hs)).ne')
    (continuousOn_const.sub hc) fun x hx y hy =>
      entropy_tangent (hp x hx) (hq x hx) (hp y hy) (hq y hy)

end IntegralBalance

end JabinWang
