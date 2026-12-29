import JabinWang.JFA.TestRates

/-!
# Consistency of free streaming

Large velocities do not need a first moment. If they exceed a bound
fixed by the support of the test, both endpoints and the derivative
vanish. Periodic wrapping is handled through the germ condition.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ContDiff Topology

variable {Y ι V J : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Coordinates ι Y V}
    {B : Boundary Y} {ψ : ℝ × Y → ℝ}

def Inertial (X : Coordinates ι Y V) : Prop :=
  ∀ (h : ℝ) y, X.move (y + h • X.move y 0) 0 = X.move y 0

theorem flight_taylor (hX : Inertial X) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h t : ℝ, ∀ y,
      |ψ (t+h,y+h • X.move y 0) - ψ (t,y) - h * flight X ψ (t,y)| ≤ C * h^2 := by
  obtain ⟨L,hL,hφ⟩ := test_linear hd hs
  obtain ⟨R,_,hr⟩ := flight_speed X hs
  refine ⟨L * R^2,by positivity,fun h t y => ?_⟩
  let v := ((1:ℝ),X.move y 0)
  by_cases hv : ‖v‖ ≤ R
  · have he := hφ (t,y) (h • v)
    rw [show (t,y)+h • v = (t+h,y+h • X.move y 0) by simp [v],map_smul,smul_eq_mul,
      Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
    refine he.trans ?_
    rw [mul_right_comm L,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity)
  · have hz : (t,y) ∉ tsupport ψ := fun hz => hv (hr _ hz)
    have hz' : (t+h,y+h • X.move y 0) ∉ tsupport ψ := by
      intro he
      have hh := hr _ he
      simp only [hX h y] at hh
      exact hv hh
    rw [image_eq_zero_of_notMem_tsupport hz',image_eq_zero_of_notMem_tsupport hz,
      flight,fderiv_of_notMem_tsupport ℝ hz,ContinuousLinearMap.zero_apply,mul_zero,
      sub_zero,sub_zero,abs_zero]
    positivity

variable [MeasurableSpace Y] {m : Measure Y} {R : ℝ → Rule m J}

structure Streaming (X : Coordinates ι Y V) (B : Boundary Y) (R : ℝ → Rule m J) : Prop where
  fixed : Inertial X
  glued : ∀ φ : ℝ × Y → ℝ, HasCompactSupport φ → B.Glued φ →
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ t : ℝ, ∀ᵐ y ∂m,
      φ (t,(R h).stream.fwd y) = φ (t,y + h • X.move y 0)

theorem Streaming.error (u : Streaming X B R) (hd : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (hg : B.Glued ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s t : ℝ, |s-t| ≤ h →
      ∀ᵐ y ∂m, |ψ (s+h,(R h).stream.fwd y) - ψ (s,y) - h * flight X ψ (t,y)| ≤
        C * h * Real.sqrt h := by
  obtain ⟨L,hL,hφ⟩ := flight_taylor u.fixed hd hs
  obtain ⟨A,hA⟩ := smooth_rate hd hs
  obtain ⟨D,hD⟩ := flight_rate X hd hs
  obtain ⟨δ,hδ,hg'⟩ := Metric.eventually_nhds_iff.mp (u.glued ψ hs hg)
  have ha := hA.positive
  have hd' := hD.positive
  let C := (2*A+D) / δ^2
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨L+D+C,by positivity,fun h hh hl s t ht => ?_⟩
  have hscale : (L+D+C) * h^2 ≤ (L+D+C) * h * Real.sqrt h := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (small_step hh hl) (by positivity)
  by_cases he : h < δ
  · filter_upwards [hg' (show dist h 0 < δ by rwa [Real.dist_eq,sub_zero,abs_of_pos hh]) (s+h)]
      with y hy
    rw [hy]
    refine le_trans ?_ hscale
    rw [show ψ (s+h,y+h • X.move y 0) - ψ (s,y) - h * flight X ψ (t,y) =
      (ψ (s+h,y+h • X.move y 0) - ψ (s,y) - h * flight X ψ (s,y)) +
        h * (flight X ψ (s,y) - flight X ψ (t,y)) by ring]
    refine (abs_add_le _ _).trans (le_trans (add_le_add (hφ _ _ _) ?_)
      (show L*h^2 + D*h^2 ≤ (L+D+C)*h^2 by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (sq_nonneg _)))
    rw [abs_mul,abs_of_pos hh,show D*h^2 = h*(D*h) by ring]
    exact mul_le_mul_of_nonneg_left ((hD.time _ _ _).trans (mul_le_mul_of_nonneg_left ht hd')) hh.le
  · refine ae_of_all _ fun y => ?_
    have hl' : 2*A+D ≤ C*h^2 := by
      calc
        _ = C*δ^2 := (div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)).symm
        _ ≤ _ := by gcongr; exact le_of_not_gt he
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add (hA.bound _) (hA.bound _))) ?_).trans
      ((show A+A+D ≤ (L+D+C)*h^2 by nlinarith [mul_nonneg (add_nonneg hL hd') (sq_nonneg h)]).trans
        hscale))
    rw [abs_mul,abs_of_pos hh]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans (hD.bound _)


end
end JabinWang.JFA.Split
