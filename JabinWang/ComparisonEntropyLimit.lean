import JabinWang.ComparisonApproximation

/-!
# Convergence of the entropy curve in the integral comparison
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

namespace Approximation

variable (h : Approximation vₙ gₙ p g c B C t)
  (hpath : Path q w e F f κ W U τ t)

private theorem pairing {y : ℝ × Cell d → ℝ} (q : ℝ → (Fin N → Cell d) → ℝ)
    (hy : ∀ z, 0 < y z) :
    referencePairing q (Function.curry y) = observation q (logarithm (Function.curry y)) := by
  funext a
  refine integral_congr_ae (ae_of_all _ fun x => congrArg (q a x * ·) ?_)
  exact log_productDensity (a := Function.curry y a) (x := x) fun i => hy (a,x i)

include h hpath

theorem curve_limit (hs : s ∈ Icc 0 t) (A : ℝ → ℝ) :
    Tendsto (fun n => curve q A (Function.curry (vₙ n)) s) atTop
      (𝓝 (curve q A (Function.curry p) s)) := by
  have hi (n) := pairing q (y := vₙ n) fun z => h.positive.trans_le ((h.seq n).lower z)
  have hl := pairing q (y := p) fun z => h.positive.trans_le (h.limit.lower z)
  simp only [curve, hi, hl]
  exact (tendsto_const_nhds.sub (h.logs.observe (ρ := q) hs
    (hpath.solution.mass s hs))).div_const _

theorem integral (hs : s ∈ Icc 0 t)
    (hm : ∀ n a, (∫ x, vₙ n (a,x) ∂torusVolume d) = 1)
    {A : ℝ → ℝ} (ha : ContinuousOn A (Icc 0 t)) :
    Tendsto (fun n => ∫ a in (0 : ℝ)..s,
        (curve q A (Function.curry (vₙ n)) a + 1 / (N : ℝ))) atTop
      (𝓝 (∫ a in (0 : ℝ)..s, (curve q A (Function.curry p) a + 1 / (N : ℝ)))) := by
  let L := max (-Real.log c) (Real.log B)
  have hl (n) : LogPath (Function.curry (vₙ n)) t L :=
    ⟨(h.seq n).continuous.measurable, fun a _ x => h.positive.trans_le ((h.seq n).lower (a,x)),
      fun a _ => hm n a, h.logs.bound n⟩
  have hi (n) := pairing q (y := vₙ n) fun z => h.positive.trans_le ((h.seq n).lower z)
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hA : Integrable A (volume.restrict (Ioc 0 s)) :=
    ((ha.mono hsub).intervalIntegrable_of_Icc hs.1).1
  have hdom := ((hA.norm.add (integrable_const (N * L))).div_const (N : ℝ)).add
    (integrable_const (1 / (N : ℝ)))
  simp only [intervalIntegral.integral_of_le hs.1]
  refine tendsto_integral_of_dominated_convergence
    (fun a => (‖A a‖ + N * L) / N + 1 / (N : ℝ)) ?_ hdom ?_ ?_
  · intro n
    simp only [curve, hi, div_eq_mul_inv]
    exact ((hA.aestronglyMeasurable.sub
      ((hl n).observation_measurable hpath.solution.measurable).aestronglyMeasurable).mul
      aestronglyMeasurable_const).add aestronglyMeasurable_const
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a has
    have hat := hsub (Ioc_subset_Icc_self has)
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq (Real.norm_of_nonneg (by positivity))))
    rw [curve, hi, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg N)]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add le_rfl
      ((hl n).observation_bound hat (ae_of_all _ (hpath.solution.nonneg a))
        (hpath.solution.mass a hat)))) (Nat.cast_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a has
    exact (h.curve_limit hpath (hsub (Ioc_subset_Icc_self has)) A).add_const _

end Approximation

end RoughReference

end JabinWang
