import JabinWang.InviscidSmoothLog
import JabinWang.InviscidKL

/-!
# Uniform smooth bounds on a finite slab

The comparison can use sharper moment constants supplied independently.
Here compactness gives one choice for every smooth positive reference.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Real Finset FirstOrder
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {A L B G t c : ℝ}

def MomentBounds (K : Fin d → Cell d → ℝ) (r : ℝ → Cell d → ℝ) (A B t : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t),
    ((∀ j u, |K j u| ≤ A) ∧ ScoreGrowth (law (r s)) (logScore (r s)) B) ∨
      (OddVelocity K A ∧ SlopeGrowth (law (r s)) (logScore (r s)) B)

theorem smooth_path (hr : SmoothReference r t c) (hc : 0 < c) :
    ∃ C, LogPath r t C := by
  have h := safeLog_test hr hc
  obtain ⟨C, hC⟩ := h.periodic.boundedOn h.smooth.continuous t
  refine ⟨C, hr.smooth.continuous.measurable, fun q hq x => hc.trans_le (hr.lower q hq x),
    hr.mass, fun q hq x => ?_⟩
  have he : safeLog c r (q, x) = log (r q x) := congrFun (safeLog_eq hr hc hq) x
  rw [← he]
  exact hC (q, x) hq

theorem smooth_moment_path (hr : SmoothReference r t c) (hc : 0 < c)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hB : 0 ≤ B) (hb : ∀ u, |D u| ≤ L)
    (hm : MomentBounds K r A B t) :
    MomentPath K D r (testGradient (safeLog c r)) A L B t := by
  refine ⟨fun j => ((safeLog_test hr hc).derivative j).smooth.continuous.measurable, ?_⟩
  filter_upwards [hm, ae_restrict_mem measurableSet_Icc] with q hq hqt
  rw [safeLog_grad hr hc hqt]
  exact ⟨smooth_slice (hr.slice q) (fun x => hc.trans_le (hr.lower q hqt x)) (hr.mass q hqt),
    hA, hL, hB, hb, hq⟩

theorem Test.family_bound {ι : Type*} [Fintype ι] {φ : ι → ℝ × Cell d → ℝ}
    (h : ∀ i, Test (φ i)) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ Icc 0 t, ∀ i x, |φ i (q, x)| ≤ C := by
  choose B hB using fun i => (h i).periodic.boundedOn (h i).smooth.continuous t
  exact ⟨∑ i, |B i|, sum_nonneg fun i _ => abs_nonneg _, fun q hq i x =>
    (hB i (q, x) hq).trans ((le_abs_self _).trans (single_le_sum
      (fun j _ => abs_nonneg (B j)) (mem_univ i)))⟩

theorem smooth_bounds (hr : SmoothReference r t c) (hc : 0 < c)
    (he : Orthonormal ℝ e) (hk : VelocityBound K A) :
    ∃ B, 0 ≤ B ∧ MomentBounds K r A B t ∧ ScoreBound e (fun q => logScore (r q)) B t := by
  have h := safeLog_test hr hc
  obtain ⟨C, hC, hb⟩ := Test.family_bound h.derivative t
  obtain ⟨H, hH, hh⟩ := Test.family_bound
    (fun k : Fin d × Fin d => (h.derivative k.2).derivative k.1) t
  have hCH := add_nonneg hC hH
  have h₁ (q) (hq : q ∈ Icc 0 t) (j x) : |logScore (r q) j x| ≤ C + H := by
    rw [← safeLog_grad hr hc hq]
    exact (hb q hq j x).trans (le_add_of_nonneg_right hH)
  refine ⟨d * (C + H), by positivity, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    have hp (x) := hc.trans_le (hr.lower q hq x)
    have hs := smooth_slice (hr.slice q) hp (hr.mass q hq)
    rcases hk with hf | ⟨_, ho⟩
    · exact Or.inl ⟨hf, hs.growth hCH (h₁ q hq)⟩
    refine Or.inr ⟨ho, hs.slope (fun j => (log_test (hr.slice q) hp).partial j) hCH ?_⟩
    intro i j x
    have hg : (fun y => spacePartial j (safeLog c r) (q, y)) = logScore (r q) j :=
      congrFun (safeLog_grad hr hc hq) j
    rw [← hg, ← (h.derivative j).partial q i]
    exact (hh q hq (i, j) x).trans (le_add_of_nonneg_left hC)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    intro x
    refine (norm_sum_le univ (fun j => logScore (r q) j x • e j)).trans ?_
    have hle (j : Fin d) (_ : j ∈ Finset.univ) :
        ‖logScore (r q) j x • e j‖ ≤ C + H := by
      rw [norm_smul, he.norm_eq_one j, mul_one, norm_eq_abs]
      exact h₁ q hq j x
    simpa [mul_add] using (Finset.sum_le_sum (s := univ) (f := fun j => ‖logScore (r q) j x • e j‖)
      (g := fun _ => C + H) hle)

theorem safeLog_score (hr : SmoothReference r t c) (hc : 0 < c)
    (hb : ScoreBound e (fun q => logScore (r q)) G t) :
    ScoreBound e (testGradient (safeLog c r)) G t := by
  filter_upwards [hb, ae_restrict_mem measurableSet_Icc] with q hq hqt
  intro x
  simpa only [gradientVector, safeLog_grad hr hc hqt] using hq x

end JabinWang.Inviscid
