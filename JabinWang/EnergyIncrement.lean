import JabinWang.EnergyAverages
import JabinWang.EntropyQuadratic

/-!
# The square distance of regular time averages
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

noncomputable def energy (p q : ℝ × Cell d → ℝ) (s : ℝ) : ℝ :=
  squareGap (torusVolume d) (fun x => p (s,x)) (fun x => q (s,x))

private theorem square_bound {x y : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B') :
    ‖(x - y) ^ 2‖ ≤ (B + B') ^ 2 := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hx hy)) 2

theorem integrable_square (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    (s : ℝ) : Integrable (fun x => (p (s,x) - q (s,x)) ^ 2) (torusVolume d) :=
  Integrable.of_bound (((hp.slices s).continuous.sub
    (hq.slices s).continuous).pow 2).aestronglyMeasurable ((B+B')^2)
      (ae_of_all _ fun x => square_bound (hp.bounded (s,x)) (hq.bounded (s,x)))

theorem energy_continuous (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C') :
    Continuous (energy p q) := by
  rw [continuous_iff_continuousAt]
  intro s
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (B+B')^2)
    (Eventually.of_forall fun t => (integrable_square hp hq t).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ =>
      square_bound (hp.bounded _) (hq.bounded _)) (integrable_const _) ?_
  filter_upwards with x
  have hc := ((hp.continuous.sub hq.continuous).pow 2).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  exact hc.continuousAt

theorem energy_limit (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    (hh : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝[>] 0)) (s : ℝ) :
    Tendsto (fun n => energy (timeAverage (h n) p) (timeAverage (h n) q) s)
      atTop (𝓝 (energy p q s)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (B+B')^2)
    (fun n => (integrable_square (hp.average (hh n)) (hq.average (hh n)) s).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun _ =>
      square_bound ((hp.average (hh n)).bounded _) ((hq.average (hh n)).bounded _)) ?_
  filter_upwards with x
  exact (((timeAverage_tendsto hp.continuous (s,x)).comp ht).sub
    ((timeAverage_tendsto hq.continuous (s,x)).comp ht)).pow 2

theorem increment (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    {r : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    energy (timeAverage r p) (timeAverage r q) s -
      energy (timeAverage r p) (timeAverage r q) 0 =
      2 * ∫ t in (0 : ℝ)..s,
        pair (fun y => timeQuotient r p y - timeQuotient r q y)
          (fun y => timeAverage r p y - timeAverage r q y) t := by
  let u := fun y => timeAverage r p y - timeAverage r q y
  let v := fun y => timeQuotient r p y - timeQuotient r q y
  have hu : Continuous u := (timeAverage_continuous hp.continuous r).sub
    (timeAverage_continuous hq.continuous r)
  have hv : Continuous v := (quotient_continuous hp.continuous r).sub
    (quotient_continuous hq.continuous r)
  have hi : Integrable (fun y => v y * u y) (cellSlab d s) := by
    refine Integrable.of_bound (hv.mul hu).aestronglyMeasurable
      ((‖r⁻¹‖ * (B+B) + ‖r⁻¹‖ * (B'+B')) * (B+B')) (ae_of_all _ fun y => ?_)
    have hm := (norm_sub_le _ _).trans
      (add_le_add (timeQuotient_bound hp.bounded r y) (timeQuotient_bound hq.bounded r y))
    have hn := (norm_sub_le _ _).trans
      (add_le_add ((hp.average hr).bounded y) ((hq.average hr).bounded y))
    rw [norm_mul]
    exact mul_le_mul hm hn (norm_nonneg _) ((norm_nonneg _).trans hm)
  have hpt := hp.average hr
  have hqt := hq.average hr
  rw [energy, energy, squareGap, squareGap,
    ← integral_sub (integrable_square hpt hqt s) (integrable_square hpt hqt 0),
    (pair_integral hi hs).2, integral_prod_symm _ hi, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hc : Continuous (fun t => 2 * (v (t,x) * u (t,x))) :=
    continuous_const.mul ((hv.mul hu).comp (continuous_id.prodMk continuous_const))
  have hd (t : ℝ) (_ : t ∈ Set.uIcc 0 s) :
      HasDerivAt (fun t => u (t,x)^2) (2 * (v (t,x) * u (t,x))) t := by
    have hder : HasDerivAt (fun t => u (t,x)) (v (t,x)) t :=
      (average_derivative hp.continuous r t x).sub (average_derivative hq.continuous r t x)
    convert hder.pow 2 using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hs,restrict_Ioc_eq_restrict_Icc,integral_const_mul] at he
  exact he.symm

end FlowEnergy

end JabinWang
