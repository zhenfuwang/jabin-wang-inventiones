import JabinWang.PeriodicSquare

/-!
# Comparison to the uniform density and the divergence source
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {J L : Axis N d → Config N d → ℝ}

theorem lap_sub (hp : JointPeriodicTest p) (hq : JointPeriodicTest q) :
    jointLaplacian (fun x => p x - q x) = fun x => jointLaplacian p x - jointLaplacian q x := by
  simp only [lap_sum, grad_sub hp hq, fun a => grad_sub (grad_test hp a) (grad_test hq a),
    Finset.sum_sub_distrib]

theorem lap_const (N d : ℕ) (c : ℝ) :
    jointLaplacian (fun _ : Config N d => c) = fun _ => 0 := by
  funext x
  simp [jointLaplacian]

theorem forward_sub (hp : JointPeriodicTest p) (hq : JointPeriodicTest q)
    (hj : ∀ a, JointPeriodicTest (J a)) (hl : ∀ a, JointPeriodicTest (L a)) (σ : ℝ) :
    forward σ (fun x => p x - q x) (fun a x => J a x - L a x) =
      fun x => forward σ p J x - forward σ q L x := by
  funext x
  simp only [forward, divergence, lap_sub hp hq, fun a => grad_sub (hj a) (hl a) a,
    Finset.sum_sub_distrib]
  ring

theorem slope_sub (hp : JointPeriodicTest p) (hf : JointPeriodicTest φ)
    (hg : JointPeriodicTest ψ) :
    slope p (fun x => φ x - ψ x) = slope p φ - slope p ψ := by
  have ht := (JointPeriodicTest.const 2).mul hp
  simp only [slope,mul_sub]
  exact integral_sub (ht.mul hf).integral (ht.mul hg).integral

theorem slope_young (hp : JointPeriodicTest p) (hf : JointPeriodicTest φ) (ht : 0 < t) :
    slope p φ ≤ t⁻¹ * normSq p + t * normSq φ := by
  unfold slope normSq
  have ha := (hp.pow 2).integral.const_mul t⁻¹
  have hb := (hf.pow 2).integral.const_mul t
  rw [← integral_const_mul,← integral_const_mul, ← integral_add ha hb]
  refine integral_mono (((JointPeriodicTest.const 2).mul hp).mul hf).integral (ha.add hb)
    fun x => ?_
  dsimp only
  field_simp
  nlinarith only [sq_nonneg (p x - t * φ x)]

/-- The uniform law has residual -div b. Treat it as a source in
the equation for the centered density, with an arbitrary time scale t. -/
theorem centered_slope {δ : ℝ} (hσ : 0 < σ) (hb : ∀ a, JointPeriodicTest (b a))
    (hr : ∀ x, -r ≤ divergence b x)
    (hp : JointPeriodicTest p) (hj : ∀ a, JointPeriodicTest (J a))
    (he : ∀ a x, |J a x - b a x * p x| ≤ δ * p x) (ht : 0 < t) :
    slope (fun x => p x - 1) (forward σ p J) ≤
      (r+t⁻¹) * normSq (fun x => p x - 1) +
        (t * normSq (divergence b) + factor N d σ δ * normSq p) := by
  have hk := JointPeriodicTest.const (N := N) (d := d) 1
  have hu := hp.sub hk
  have hj' (a) := (hj a).sub (hb a)
  have he' (a x) : |J a x - b a x - b a x * (p x - 1)| ≤ δ * p x := by
    rw [show J a x - b a x - b a x * (p x - 1) = J a x - b a x * p x by ring]
    exact he a x
  have h := forward_bound hσ hb hr hu hj' hp he'
  rw [forward_sub hp hk hj hb σ,
    slope_sub hu (forward_test σ hp hj) (forward_test σ hk hb)] at h
  have h0 : forward σ (fun _ => 1) b = fun x => -divergence b x := by
    funext x
    simp [forward, lap_const]
  have hs := slope_young hu (forward_test σ hk hb) ht
  rw [show normSq (forward σ (fun _ => 1) b) = normSq (divergence b) by
    simp only [normSq,h0,neg_sq]] at hs
  linarith only [h,hs]

end PeriodicFlow

end JabinWang
