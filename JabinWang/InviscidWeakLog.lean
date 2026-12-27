import JabinWang.InviscidLogParts
import JabinWang.InviscidSeparation
import JabinWang.InviscidWeakTest

/-!
# The logarithm of a positive weak heat solution

Only the first derivatives of the averaged density need to be bounded.
The divergence identity for the logarithm is an identity of distributions.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {c C B R σ t : ℝ}

noncomputable def quotientGradient (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (q : ℝ) (j : Fin d) (x : Cell d) := g q j x / p (q, x)

noncomputable def logHeat (e : Fin d → E) (σ : ℝ) (p b : ℝ × Cell d → ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) (z : ℝ × Cell d) :=
  b z / p z + σ * testPower e (quotientGradient p g) z

theorem log_range {x : ℝ} (hc : 0 < c) (hl : c ≤ x) (hu : x ≤ B) :
    ‖Real.log x‖ ≤ max (-Real.log c) (Real.log B) := by
  rw [Real.norm_eq_abs, abs_le, neg_le]
  exact ⟨(neg_le_neg (Real.log_le_log hc hl)).trans (le_max_left _ _),
    (Real.log_le_log (hc.trans_le hl) hu).trans (le_max_right _ _)⟩

theorem LipschitzTest.log (h : LipschitzTest p a g C) (hc : 0 < c) (hl : ∀ z, c ≤ p z) :
    LipschitzTest (fun z => Real.log (p z)) (fun z => a z / p z) (quotientGradient p g)
      (C / c) := by
  obtain ⟨B, hb⟩ := h.bounded
  obtain ⟨R, hr⟩ := h.time_bound
  have hu (z) := (le_abs_self (p z)).trans (hb z)
  refine ⟨h.continuous.log (fun z => (hc.trans_le (hl z)).ne'),
    fun b z => congrArg Real.log (h.periodic b z),
    ⟨_, fun z => log_range hc (hl z) (hu z)⟩,
    h.time.log h.continuous (bounded_local h.time_measurable hr) hc hl hu,
    h.time_measurable.div h.continuous.measurable,
    ⟨R / c, fun z => quotient_bound hc (hl z) (hr z)⟩, ?_,
    fun j => (h.measurable j).div h.continuous.measurable,
    fun j q x => quotient_bound hc (hl (q, x)) (h.bound j q x)⟩
  exact fun j => (h.space j).log h.continuous (bounded_local (h.measurable j)
    (fun z => h.bound j z.1 z.2)) hc hl hu

theorem WeakHeat.log (h : WeakHeat σ g a b C t) (he : Orthonormal ℝ e)
    (hp : LipschitzTest p a g C) (hc : 0 < c) (hl : ∀ z, c ≤ p z)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), RegularSlice (fun x => p (q, x)) (g q) c C) :
    WeakHeat σ (quotientGradient p g) (fun z => a z / p z) (logHeat e σ p b g) (C / c) t := by
  have hu := hp.log hc hl
  refine ⟨⟨fun j => measurable_const.mul (hu.measurable j), ?_, ?_⟩, ?_⟩
  · intro q _ j x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu.bound j q x) (abs_nonneg _)
  · filter_upwards [hs, h.path.slices] with q hq hd
    have hw := hq.log_divergence hc hd
    have heq : (fun x => a (q, x) / p (q, x) - logHeat e σ p b g (q, x)) =
        fun x => (a (q, x) - b (q, x)) / p (q, x) - σ * ∑ j, (g q j x / p (q, x)) ^ 2 := by
      funext x
      rw [logHeat, power_eq he]
      simp only [quotientGradient, sub_div, sub_add_eq_sub_sub]
    rw [heq]
    exact hw
  · intro hz
    filter_upwards [h.zero hz] with z hz'
    simp [logHeat, hz, hz']

theorem SourceBound.log (h : SourceBound F b R t) (he : Orthonormal ℝ e)
    (hp : LipschitzTest p a g C) (hc : 0 < c) (hl : ∀ z, c ≤ p z) (σ : ℝ) :
    SourceBound F (logHeat e σ p b g) (R / c + |σ| * (d * (C / c)) ^ 2) t := by
  have hu := hp.log hc hl
  have hg : RegularGradient (quotientGradient p g) (C / c) t :=
    ⟨hu.measurable, fun q _ j x => hu.bound j q x⟩
  refine ⟨(h.measurable.div hp.continuous.measurable).add (measurable_const.mul
    ((gradient_measurable e hu.measurable).norm.measurable.pow_const 2)), ?_⟩
  filter_upwards [h.bound, Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with z hz ht
  unfold logHeat
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, norm_mul, Real.norm_eq_abs σ, testPower, norm_pow, norm_norm]
  refine add_le_add ((quotient_bound hc (hl z) hz).trans_eq ?_) ?_
  · ring
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg.norm he ht) 2)
      (abs_nonneg σ)).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
        (norm_nonneg _)))

end JabinWang.Inviscid
