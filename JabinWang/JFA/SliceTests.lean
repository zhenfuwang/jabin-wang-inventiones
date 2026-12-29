import JabinWang.JFA.GridFamily
import JabinWang.JFA.FaceCutoff

/-!
# Interior tests determine a trace even on a periodic cell

Testing away from the faces suffices because the volume is supported
in the interior up to a null set. Entropy compactness then promotes
convergence of smooth pairings to weak convergence in L¹.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped ContDiff ENNReal Topology
variable {Y I : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : Boundary Y} {φ : Y → ℝ}

structure Static (B : Boundary Y) (φ : Y → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  glued : B.Glued (fun w => φ w.2)

variable [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    {m : Measure Y} {G : Weighting m} {p q : Y → ℝ} {E L : ℝ}

def observe (m : Measure Y) (p φ : Y → ℝ) := ∫ y, p y * φ y ∂m

omit [FiniteDimensional ℝ Y] in
theorem Static.top (h : Static B φ) : MemLp φ ∞ m := by
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  exact memLp_top_of_bound h.smooth.continuous.aestronglyMeasurable C (ae_of_all _ hC)

theorem trace_unique (hi : B.Interior m) (hp : Density m p) (hq : Density m q)
    (he : ∀ φ, Static B φ → observe m p φ = observe m q φ) :
    p =ᵐ[m] q := by
  obtain ⟨O,ho,ha,hsep⟩ := hi
  obtain ⟨χ,hd,hs,hb,hc,ht⟩ := face_cutoff ho
  have hm (n) : MemLp (χ n) ∞ m := top_of_abs (hd n).continuous.measurable
    (C := 1) fun y => (abs_of_nonneg (hb n y).1).le.trans (hb n y).2
  have h (n) : p * χ n =ᵐ[m] q * χ n := by
    refine ae_eq_of_integral_contDiff_smul_eq
      (hp.integrable.mul_of_top_left (hm n)).locallyIntegrable
      (hq.integrable.mul_of_top_left (hm n)).locallyIntegrable ?_
    intro f hf hf'
    have hg : Static B (χ n * f) := by
      refine ⟨(hd n).mul hf,(hs n).mul_right,Boundary.glued_interior hsep ?_⟩
      intro y hy t
      filter_upwards [(continuous_snd.tendsto (t,y)).eventually (hc n y hy)] with w hw
      exact mul_eq_zero_of_left hw _
    simpa only [observe,Pi.mul_apply,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm]
      using he _ hg
  filter_upwards [ha,ae_all_iff.mpr h] with y hy heq
  have hlim : Tendsto (fun n => p y * χ n y) atTop (𝓝 (q y * 1)) :=
    (tendsto_const_nhds.mul (ht y hy)).congr' (Eventually.of_forall fun n => (heq n).symm)
  simpa using (tendsto_nhds_unique hlim (tendsto_const_nhds.mul (ht y hy))).symm

theorem trace_weak {U : Ultrafilter I} {u : I → Y → ℝ}
    (hi : B.Interior m) (hg : Density m G.g) (hu : ∀ i, Slice G (u i) E L)
    (hp : Density m p)
    (ht : ∀ φ, Static B φ →
      Tendsto (fun i => observe m (u i) φ) (U : Filter I) (𝓝 (observe m p φ))) :
    Weak m U u p := by
  obtain ⟨q,hq,h⟩ := slice_limit (U := U) hg hu
  have he := trace_unique hi hq hp fun φ hφ => tendsto_nhds_unique (h φ hφ.top) (ht φ hφ)
  intro f hf
  erw [← integral_congr_ae (he.mul (ae_eq_refl f))]
  exact h f hf

end
end JabinWang.JFA.Split
