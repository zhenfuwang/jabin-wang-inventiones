import JabinWang.JFA.VelocityGenerator

/-!
# Uniform bounds and time variation of the two test operators
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ContDiff

variable {Y ι V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
    {e : OrthonormalBasis (Fin d) ℝ V} {X : Coordinates ι Y V}
    {M τ : ℝ} {ψ : ℝ × Y → ℝ}

structure RateControl (f : ℝ × Y → ℝ) (D : ℝ) : Prop where
  positive : 0 ≤ D
  bound : ∀ z, |f z| ≤ D
  time : ∀ s t y, |f (s,y) - f (t,y)| ≤ D * |s-t|

omit [NormedSpace ℝ Y] in
theorem time_distance (s t : ℝ) (y : Y) : ‖(s,y) - (t,y)‖ = |s-t| := by
  simp [Prod.norm_def,Real.norm_eq_abs]

theorem smooth_rate (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∃ D, RateControl ψ D := by
  obtain ⟨C,hC,h⟩ := test_bound hd hs
  obtain ⟨D,hD,k⟩ := test_lip hd hs
  refine ⟨C+D,add_nonneg hC hD,fun z => ?_,fun s t y => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (h _).trans (le_add_of_nonneg_right hD)
  · rw [← Real.norm_eq_abs,← time_distance s t y]
    exact (k _ _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (norm_nonneg _))

theorem derivative_rate (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (R : ℝ) :
    ∃ D, ∀ u : Y → ℝ × Y, (∀ y, ‖u y‖ ≤ R) →
      RateControl (fun z => fderiv ℝ ψ z (u z.2)) D := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ ψ) := hd.fderiv_right (by simp)
  obtain ⟨C,hC,h⟩ := test_bound hf (hs.fderiv ℝ)
  obtain ⟨L,hL,k⟩ := test_lip hf (hs.fderiv ℝ)
  refine ⟨(C+L)*R,fun u hu => ?_⟩
  have hR := (norm_nonneg _).trans (hu 0)
  refine ⟨by positivity,fun z => ?_,fun s t y => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ ψ z).le_opNorm _).trans
      (mul_le_mul ((h _).trans (le_add_of_nonneg_right hL)) (hu _) (norm_nonneg _) (by positivity))
  · rw [← ContinuousLinearMap.sub_apply,← Real.norm_eq_abs,← time_distance s t y,
      mul_right_comm (C+L)]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((k _ _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (norm_nonneg _)))
      (hu _) (norm_nonneg _) (by positivity))

theorem collision_rate (hX : CanonicalFrame X) (e : OrthonormalBasis (Fin d) ℝ V)
    (M τ : ℝ) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∃ D, 0 ≤ D ∧ ∀ b : ι → V, (∀ i, ‖b i‖ ≤ M) → RateControl (collision X e τ ψ b) D := by
  obtain ⟨C,h⟩ := derivative_rate hd hs (Fintype.card ι * |M|)
  obtain ⟨D,hD⟩ := smooth_rate (laplacian_smooth X e hd) (laplacian_compact X e hd hs)
  have hc := (h 0 (fun _ => by simp; positivity)).positive
  have hd' := hD.positive
  refine ⟨C + |τ| * D,by positivity,fun b hb => ?_⟩
  have hf := h (fun _ => (0,vector X b)) (fun _ => by
    simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact vector_bound hX (fun i => (hb i).trans (le_abs_self M)))
  refine ⟨by positivity,fun z => ?_,fun s t y => ?_⟩
  · unfold collision
    refine (abs_add_le _ _).trans (add_le_add (hf.bound z) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD.bound _) (abs_nonneg _)
  · unfold collision
    rw [add_sub_add_comm,← mul_sub,add_mul]
    refine (abs_add_le _ _).trans (add_le_add (hf.time s t y) ?_)
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD.time _ _ _) (abs_nonneg _)

omit [Fintype ι] in
theorem flight_continuous (X : Coordinates ι Y V) (hd : ContDiff ℝ ∞ ψ) :
    Continuous (flight X ψ) :=
  (hd.continuous_fderiv (by simp)).clm_apply (continuous_const.prodMk
    (X.continuous_move.comp (continuous_snd.prodMk continuous_const)))

omit [Fintype ι] in
theorem flight_speed (X : Coordinates ι Y V) (hs : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ tsupport ψ, ‖((1:ℝ),X.move z.2 0)‖ ≤ R := by
  have hc : Continuous (fun z : ℝ × Y => ((1:ℝ),X.move z.2 0)) :=
    continuous_const.prodMk (X.continuous_move.comp (continuous_snd.prodMk continuous_const))
  obtain ⟨R,hR⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨|R|,abs_nonneg _,fun z hz => (hR z hz).trans (le_abs_self R)⟩

omit [Fintype ι] in
theorem flight_rate (X : Coordinates ι Y V) (hd : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) : ∃ D, RateControl (flight X ψ) D := by
  obtain ⟨R,hR,hr⟩ := flight_speed X hs
  obtain ⟨D,h⟩ := derivative_rate hd hs R
  let u := fun y => if ‖((1:ℝ),X.move y 0)‖ ≤ R then ((1:ℝ),X.move y 0) else 0
  have he : flight X ψ = fun z => fderiv ℝ ψ z (u z.2) := by
    funext z
    unfold flight u
    split
    · rfl
    · rw [fderiv_of_notMem_tsupport ℝ (show z ∉ tsupport ψ from fun hz => by
        have := hr z hz
        contradiction)]
      rfl
  rw [he]
  exact ⟨D,h u fun y => by unfold u; split <;> simp_all only [norm_zero]⟩


end
end JabinWang.JFA.Split
