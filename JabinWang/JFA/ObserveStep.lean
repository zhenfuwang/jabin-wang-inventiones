import JabinWang.JFA.WeakCurrent
import JabinWang.JFA.FlightConsistency

/-!
# Integration of the local errors against probability densities
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ContDiff

section Observation
variable {E I : Type*} [MeasurableSpace E] {m : Measure E} {p f g u : E → ℝ}
    {A C D h : ℝ} [Fintype I] [DecidableEq I]

theorem observe_bound (hp : Density m p) (hb : ∀ y, |f y| ≤ C) :
    |observe m p f| ≤ C := weighted_abs hp (ae_of_all _ hb)

theorem observe_error (hp : Density m p) (hu : Measurable u)
    (hf : Measurable f) (hA : ∀ y, |f y| ≤ A) (hg : Measurable g) (hD : ∀ y, |g y| ≤ D)
    (he : ∀ᵐ y ∂m, |u y - f y - h * g y| ≤ C) :
    |observe m p u - observe m p f - h * observe m p g| ≤ C := by
  have hi := weighted_top hp hf hA
  have hj := weighted_top hp hg hD
  have hk : Integrable (fun y => p y * (f y + h*g y)) m := by
    exact (hi.add (hj.const_mul h)).congr (ae_of_all _ fun y => by
      simp only [Pi.add_apply,mul_add,mul_left_comm (p y) h])
  have hl := weighted_sub hp hu (hf.add (measurable_const.mul hg)) hk
    (C := C) (he.mono fun y hy => by rw [← sub_sub]; exact hy)
  simp only [observe,mul_add,mul_left_comm (p _) h,integral_add hi (hj.const_mul h),
    integral_const_mul,← sub_sub] at hl ⊢
  exact hl

theorem observe_advance (S : (I → Bool) → Shuffle m) (hp : Density m p)
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ C) :
    observe m (advance S p) f = observe m p (fun y => 𝔼 σ, f ((S σ).fwd y)) :=
  (advance_integral S hp hf (fun σ =>
    weighted_top (f := f ∘ (S σ).fwd) hp (hf.comp (S σ).mp.measurable)
      (C := C) (fun _ => hb _))).2

end Observation

variable {Y ι V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {d : ℕ}
    {e : OrthonormalBasis (Fin d) ℝ V} {X : Coordinates ι Y V}
    {m : Measure Y} {τ h : ℝ} {p : Y → ℝ} {ψ : ℝ × Y → ℝ}
    {B : Boundary Y} {J : Type*} {R : ℝ → Rule m J}

theorem collision_measurable {E : Type*} [MeasurableSpace E]
    (hX : CanonicalFrame X) (e : OrthonormalBasis (Fin d) ℝ V)
    (τ : ℝ) (hd : ContDiff ℝ ∞ ψ) {b : E → ι → V} (hb : ∀ i, Measurable fun y => b y i)
    {F : E → ℝ × Y} (hF : Measurable F) :
    Measurable fun y => collision X e τ ψ (b y) (F y) := by
  have hv : Continuous (fun a => vector X a) := by
    simp_rw [vector_zero hX]
    exact X.continuous_move.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun z : (ι → V) × ℝ × Y => collision X e τ ψ z.1 z.2) :=
    (((hd.continuous_fderiv (by simp)).comp continuous_snd).clm_apply
      (continuous_const.prodMk (hv.comp continuous_fst))).add
        (continuous_const.mul ((laplacian_smooth X e hd).continuous.comp continuous_snd))
  exact hc.measurable.comp ((measurable_pi_lambda _ hb).prodMk hF)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Fintype ι] in
theorem Streaming.observe_error (u : Streaming X B R) (hd : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (hg : B.Glued ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s t : ℝ, |s-t| ≤ h →
      ∀ p, Density m p →
      |observe m ((R h).stream.push p) (fun y => ψ (s+h,y)) - observe m p (fun y => ψ (s,y)) -
        h * observe m p (fun y => flight X ψ (t,y))| ≤ C * h * Real.sqrt h := by
  obtain ⟨C,hC,he⟩ := u.error hd hs hg
  obtain ⟨A,hA⟩ := smooth_rate hd hs
  obtain ⟨D,hD⟩ := flight_rate X hd hs
  refine ⟨C,hC,fun h hh hl s t ht p hp => ?_⟩
  have hm (a : ℝ) : Measurable fun y => ψ (a,y) :=
    hd.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  unfold observe
  rw [Shuffle.push,Function.comp_def, (R h).stream.change hp.measurable (hm _)]
  exact Split.observe_error hp ((hm _).comp (R h).stream.mp.measurable)
    (hm s) (A := A) (fun _ => hA.bound _) ((flight_continuous X hd).measurable.comp
      (measurable_const.prodMk measurable_id)) (D := D) (fun _ => hD.bound _) (he h hh hl s t ht)


end
end JabinWang.JFA.Split
