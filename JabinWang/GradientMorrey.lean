import JabinWang.GradientField
import JabinWang.MorreyLocal

/-!
# Uniform approximation of the canonical spatial gradient on every slice
-/

namespace JabinWang

open MeasureTheory Filter Set SobolevTrace
open scoped ENNReal Topology RealInnerProductSpace

namespace ContinuousGradient

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {j : Fin d}

open Morrey Metric

/-- The limsup used for joint measurability actually converges at every
point. By Morrey continuity its value is the continuous version. -/
theorem canonical_eq (hM : 0 ≤ M) (h : Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M) (j : Fin d) :
    canonicalGrad v s j = representative (canonicalGrad v s j) := by
  have hw := weak_field hM h j
  have hf := cell h.value
  have hg := cell (h.gradient j)
  have hder := (h.first j).weak_L1 hf.periodic hf.first.1 hg.periodic hg.first.1
  funext x
  have he (n) : partialAverage v (Pi.single j 1) n s x =
      smoothSeq volume (representative (canonicalGrad v s j)) n x := by
    have ht : smoothSeq volume (canonicalGrad v s j) n x =
        smoothSeq volume (representative (canonicalGrad v s j)) n x :=
      congrFun (convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
        (ae_eq_refl ((smallBump (Cell d) n).normed volume)) hw.agree.symm) x
    exact ((fderiv_mollify _ hf.local x (Pi.single j 1)).symm.trans
      (hder.smoothSeq hf.local n x)).trans ht
  unfold canonicalGrad partialVersion
  simp_rw [he]
  exact (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (φ := smallBump (Cell d)) (smallBump_tendsto (Cell d)) hw.continuous x).limsup_eq

theorem approximation (hM : 0 ≤ M) (h : Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M)
    (j : Fin d) (n : ℕ) (x : Cell d) :
    dist (canonicalGrad v s j x) (regularize (canonicalGrad v s j) n x) ≤
      2 * increment d (scale d M) 0 / 2^n := by
  obtain ⟨b,hb⟩ := torus_nearest 0 x
  let z := x + fun i => (b i : ℝ)
  have hz : z ∈ closedBall (0 : Cell d) (radius d 0) := by
    rw [mem_closedBall, dist_comm, radius_zero]
    exact hb.trans (torus_radius _)
  have hp := (h.gradient j).periodic b
  have hr : regularize (canonicalGrad v s j) n z = regularize (canonicalGrad v s j) n x :=
    smoothSeq_periodic hp _ x
  have h₁ := (weak_field hM h j).approximation (scale_pos d M).le (cost hM h) hz n
  rw [zero_add, hr, ← canonical_eq hM h j, show canonicalGrad v s j z =
    canonicalGrad v s j x from hp x] at h₁
  exact h₁

/-- The same dyadic cutoff works for all space-time points in the slab. -/
theorem uniform (hM : 0 ≤ M) (h : ∀ s ∈ Icc 0 T, Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M)
    (j : Fin d) :
    TendstoUniformlyOn (fun n (z : ℝ × Cell d) => regularize (canonicalGrad v z.1 j) n z.2)
      (fun z => canonicalGrad v z.1 j z.2) atTop (Icc 0 T ×ˢ univ) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(geometric_zero (increment d (scale d M) 0)).eventually
    (gt_mem_nhds hε)] with n hn
  exact fun z hz => (approximation hM (h _ hz.1) j n z.2).trans_lt hn

end ContinuousGradient

end JabinWang
