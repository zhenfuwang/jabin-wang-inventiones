import JabinWang.EnergySelection

/-!
# Entropy stability with a positive floor and first order spatial regularity
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

variable {d : ℕ} {s t T σ τ c b B C M L R S B' C' : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {K : Fin d → Cell d → ℝ} {f D : Cell d → ℝ}
  {p q a z : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}
  {h : ℕ → ℝ}
  {r v : ℝ → Cell d → ℝ}

variable {A ε : ℝ}

theorem range (hp : SelectedDensity r p T c B C) (t : ℝ) :
    ∀ x, p (t,x) ∈ Icc c B := fun x =>
  ⟨hp.lower _, (le_abs_self _).trans (hp.bounded (t,x))⟩

theorem log_density (hp : SelectedDensity r p T c B C) (hc : 0 < c) (t : ℝ) :
    LogDensity (torusVolume d) (fun x => p (t,x)) :=
  LogDensity.of_bounds hc (hp.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    (hp.mass _) (range hp t)

theorem square_bounds (hp : SelectedDensity r p T c B C) (hq : SelectedDensity v q T b B' C')
    (hc : 0 < c) (hb : 0 < b) (t : ℝ) :
    let D := densityKL (torusVolume d) (Function.curry p t) (Function.curry q t)
    energy p q t / (2 * max B B') ≤ D.toReal ∧ D.toReal ≤ energy p q t / (2 * min c b) :=
  (log_density hp hc t).square_bounds (log_density hq hb t) (lt_min hc hb)
    (fun x => ⟨(min_le_left c b).trans (hp.lower _),
      (range hp t x).2.trans (le_max_left _ _)⟩)
    (fun x => ⟨(min_le_right c b).trans (hq.lower _),
      (range hq t x).2.trans (le_max_right _ _)⟩)

/-- The energy comparison gives a relative entropy bound even when
second derivatives of the log densities have no integrability estimate. -/
theorem Comparison.entropy (h : Comparison r v p q T c b B C B' C' A τ σ)
    (hc : 0 < c) (hb : 0 < b) (hε : DiffusionCost τ σ C C' ε) (ht : t ∈ Icc 0 T) :
    densityKL (torusVolume d) (Function.curry p t) (Function.curry q t) ≤
      ENNReal.ofReal (upper d A ε t (2 * max B B' *
        (densityKL (torusVolume d) (r 0) (v 0)).toReal) / (2 * min c b)) := by
  have hi := (square_bounds h.left h.right hc hb 0).1
  have hB : 0 < max B B' := (hc.trans_le (range h.left 0 0).1).trans_le
    ((range h.left 0 0).2.trans (le_max_left _ _))
  have hx := (div_le_iff₀' (show 0 < 2 * max B B' by positivity)).mp hi
  have hz := densityKL_congr (m := torusVolume d) (ae_restrict_of_ae h.left.initial)
    (ae_restrict_of_ae h.right.initial)
  change densityKL (torusVolume d) (Function.curry p 0) (Function.curry q 0) = _ at hz
  rw [selected_gap h.left h.right,hz] at hx
  have hf := (log_density h.left hc t).finite (log_density h.right hb t)
  apply (ENNReal.ofReal_toReal hf).symm.le.trans
  apply ENNReal.ofReal_le_ofReal
  refine (square_bounds h.left h.right hc hb t).2.trans ?_
  refine div_le_div_of_nonneg_right ((h.bound hε t ht).trans ?_) (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left hx (exp_pos _).le) le_rfl

theorem Comparison.raw_entropy (h : Comparison r v p q T c b B C B' C' A τ σ)
    (hc : 0 < c) (hb : 0 < b) (hε : DiffusionCost τ σ C C' ε) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), densityKL (torusVolume d) (r t) (v t) ≤
      ENNReal.ofReal (upper d A ε t (2 * max B B' *
        (densityKL (torusVolume d) (r 0) (v 0)).toReal) / (2 * min c b)) := by
  filter_upwards [h.left.agree,h.right.agree,ae_restrict_mem measurableSet_Icc] with t ht ht' hT
  rw [← densityKL_congr (m := torusVolume d) (ae_restrict_of_ae ht) (ae_restrict_of_ae ht')]
  exact h.entropy hc hb hε hT

end FlowEnergy

end JabinWang
