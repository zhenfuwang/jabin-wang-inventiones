import JabinWang.EntropyDensities
import Mathlib.MeasureTheory.Function.Floor

/-!
# Bounded tests for a setwise limit

Quantize a bounded observable on a finite grid. Its pairing is uniformly
close to a finite sum of set integrals under every probability density.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {m : Measure Ω} {l : Filter ι}
  {p : ι → Ω → ℝ} {q : Ω → ℝ}

/-- Setwise convergence of probability densities implies convergence
against every bounded measurable observable. -/
theorem tendsto_of_setwise
    (hpos : ∀ i x, 0 ≤ p i x) (hmass : ∀ᶠ i in l, (∫ x, p i x ∂m) = 1)
    (hq : ∀ x, 0 ≤ q x) (hmq : (∫ x, q x ∂m) = 1)
    (hs : ∀ S : Set Ω, MeasurableSet S →
      Tendsto (fun i => ∫ x in S, p i x ∂m) l (𝓝 (∫ x in S, q x ∂m)))
    (φ : Ω → ℝ) (hφ : Measurable φ) (hC : ∃ C, ∀ x, |φ x| ≤ C) :
    Tendsto (fun i => ∫ x, p i x * φ x ∂m) l (𝓝 (∫ x, q x * φ x ∂m)) := by
  obtain ⟨C, hb⟩ := hC
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  let J := Finset.Icc ⌊-C / δ⌋ ⌊C / δ⌋
  let S (j : ℤ) := {x | ⌊φ x / δ⌋ = j}
  have hS (j : ℤ) : MeasurableSet (S j) :=
    measurableSet_eq_fun (hφ.div_const δ).floor measurable_const
  let F (r : Ω → ℝ) := ∑ j ∈ J, (∫ x in S j, r x ∂m) * (j * δ)
  have hF : Tendsto (fun i => F (p i)) l (𝓝 (F q)) :=
    tendsto_finset_sum _ fun j _ => (hs _ (hS j)).mul_const _
  have hgrid (r : Ω → ℝ) (hr : ∀ x, 0 ≤ r x) (hm : ∫ x, r x ∂m = 1) :
      |(∫ x, r x * φ x ∂m) - F r| ≤ δ := by
    have hi := integrable_of_integral_eq_one hm
    let g (j : ℤ) := (S j).indicator (fun x => r x * (j * δ))
    have hg (j) (_ : j ∈ J) : Integrable (g j) m := (hi.mul_const _).indicator (hS j)
    have hsum : F r = ∫ x, ∑ j ∈ J, g j x ∂m := by
      rw [integral_finset_sum J hg]
      exact Finset.sum_congr rfl fun j _ => by
        rw [show g j = _ from rfl, integral_indicator (hS j), integral_mul_const]
    have hiφ : Integrable (fun x => r x * φ x) m :=
      hi.mul_of_top_left (memLp_top_of_bound hφ.aestronglyMeasurable C
        (ae_of_all _ fun x => by simpa using hb x))
    rw [hsum, ← integral_sub hiφ (integrable_finset_sum J hg), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.mul_const δ) ?_).trans_eq ?_
    · filter_upwards with x
      let k := ⌊φ x / δ⌋
      have hk : k ∈ J := Finset.mem_Icc.mpr
        ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hb x)).1 hδ.le),
         Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hb x)).2 hδ.le)⟩
      rw [Finset.sum_eq_single_of_mem k hk (fun j _ hj =>
        indicator_of_notMem (show x ∉ S j from Ne.symm hj) _)]
      simp only [indicator_of_mem (show x ∈ S k from rfl), ← mul_sub,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr x)]
      have hl : (k : ℝ) * δ ≤ φ x := (le_div_iff₀ hδ).mp (Int.floor_le _)
      have hu := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (φ x / δ))
      exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hl)]
                                          unfold k; linarith) (hr x)
    · rw [integral_mul_const, hm, one_mul]
  filter_upwards [hmass, Metric.tendsto_nhds.mp hF δ hδ] with i hi h
  rw [Real.dist_eq] at h ⊢
  have h₁ := abs_le.mp (hgrid (p i) (hpos i) hi)
  have h₂ := abs_le.mp (hgrid q hq hmq)
  rw [abs_lt] at h ⊢
  unfold δ at *
  constructor <;> linarith

end JabinWang
