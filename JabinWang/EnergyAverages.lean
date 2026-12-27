import JabinWang.InviscidAverageLimit
import JabinWang.InviscidSource

/-!
# Time averages in mixed products of integrable and bounded functions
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

noncomputable def pair (p q : ℝ × Cell d → ℝ) (s : ℝ) : ℝ :=
  ∫ x, p (s,x) * q (s,x) ∂torusVolume d

noncomputable def coord (P : ℝ → Fin d → Cell d → ℝ) (j : Fin d)
    (z : ℝ × Cell d) : ℝ := P z.1 j z.2

/-- An almost everywhere limit with a spatial envelope on the covering space. -/
structure Approx (u : ℕ → ℝ × Cell d → ℝ) (p : ℝ × Cell d → ℝ)
    (m : Cell d → ℝ) : Prop where
  seq : ∀ n, Measurable (u n)
  measurable : Measurable p
  envelope : ∀ n, ∀ᵐ y ∂cellTimeVolume d, ‖u n y‖ ≤ m y.2
  limit : ∀ᵐ y ∂cellTimeVolume d, Tendsto (fun n => u n y) atTop (𝓝 (p y))

namespace Approx

variable {u v : ℕ → ℝ × Cell d → ℝ} {m k : Cell d → ℝ}

theorem sub (ha : Approx u p m) (hb : Approx v q k) :
    Approx (fun n y => u n y - v n y) (fun y => p y - q y) (fun x => m x + k x) := by
  refine ⟨fun n => (ha.seq n).sub (hb.seq n),ha.measurable.sub hb.measurable,?_,?_⟩
  · intro n
    filter_upwards [ha.envelope n,hb.envelope n] with y hy hz
    exact (norm_sub_le _ _).trans (add_le_add hy hz)
  · filter_upwards [ha.limit,hb.limit] with y hy hz
    exact hy.sub hz

theorem scale (ha : Approx u p m) (σ : ℝ) :
    Approx (fun n y => σ * u n y) (fun y => σ * p y) (fun x => |σ| * m x) := by
  refine ⟨fun n => measurable_const.mul (ha.seq n), measurable_const.mul ha.measurable,?_,
    ha.limit.mono fun _ hy => hy.const_mul _⟩
  intro n
  filter_upwards [ha.envelope n] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

theorem bound (ha : Approx u p m) :
    ∀ᵐ y ∂cellTimeVolume d, ‖p y‖ ≤ m y.2 := by
  filter_upwards [ha.limit,ae_all_iff.mpr ha.envelope] with y hy hle
  exact le_of_tendsto hy.norm (Eventually.of_forall hle)

theorem source {E' : Type*} [NormedAddCommGroup E'] {F' : Cell d → E'}
    (ha : SourceControl F' a R) (hh : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝[>] 0)) :
    Approx (fun n => timeAverage (h n) a) a (fun x => R * (1 + ‖F' x‖)) :=
  ⟨fun n => timeAverage_measurable ha.measurable (h n),ha.measurable,
    fun n => timeAverage_mono_bound (b := fun x => R * (1 + ‖F' x‖)) ha.bound (hh n),
    (timeAverage_ae ha.measurable ha.locally_integrable).mono fun _ hy => hy.comp ht⟩

theorem density (hp : RegularDensity p P c B C)
    (hh : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝[>] 0)) :
    Approx (fun n => timeAverage (h n) p) p (fun _ => B) :=
  ⟨fun n => (timeAverage_continuous hp.continuous (h n)).measurable,hp.continuous.measurable,
    fun n => ae_of_all _ (timeAverage_bound hp.bounded (hh n)),
    ae_of_all _ fun y => (timeAverage_tendsto hp.continuous y).comp ht⟩

theorem gradient (hp : RegularDensity p P c B C) (j : Fin d)
    (hh : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝[>] 0)) :
    Approx (fun n => coord (averageGradient (h n) P) j) (coord P j) (fun _ => C) :=
  ⟨fun n => timeAverage_measurable (hp.measurable j) (h n),hp.measurable j,
    fun n => ae_of_all _ (timeAverage_bound (hp.grad_bound j) (hh n)),
    (timeAverage_ae (hp.measurable j) (hp.local_grad j)).mono fun _ hy => hy.comp ht⟩

end Approx

/-- Integrability of the time pairings and convergence of their primitives. -/
structure Integrated (u : ℕ → ℝ → ℝ) (v : ℝ → ℝ) (s : ℝ) : Prop where
  seq : ∀ n, IntervalIntegrable (u n) volume 0 s
  integrable : IntervalIntegrable v volume 0 s
  limit : Tendsto (fun n => ∫ t in (0 : ℝ)..s, u n t) atTop (𝓝 (∫ t in (0 : ℝ)..s, v t))

theorem Integrated.sub {u v : ℕ → ℝ → ℝ} {w z : ℝ → ℝ}
    (hu : Integrated u w s) (hv : Integrated v z s) :
    Integrated (fun n t => u n t - v n t) (fun t => w t - z t) s := by
  refine ⟨fun n => (hu.seq n).sub (hv.seq n),hu.integrable.sub hv.integrable,?_⟩
  simp_rw [fun n => intervalIntegral.integral_sub (hu.seq n) (hv.seq n),
    intervalIntegral.integral_sub hu.integrable hv.integrable]
  exact hu.limit.sub hv.limit

theorem Integrated.sum {u : Fin d → ℕ → ℝ → ℝ} {v : Fin d → ℝ → ℝ}
    (hu : ∀ j, Integrated (u j) (v j) s) :
    Integrated (fun n t => ∑ j, u j n t) (fun t => ∑ j, v j t) s := by
  have hi (n) (j) (_ : j ∈ univ) := (hu j).seq n
  have hj (j) (_ : j ∈ univ) := (hu j).integrable
  refine ⟨?_,?_,?_⟩
  · intro n
    rw [show (fun t => ∑ j, u j n t) = ∑ j, u j n by funext t; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum univ (f := fun j => u j n) (hi n)
  · rw [show (fun t => ∑ j, v j t) = ∑ j, v j by funext t; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum univ hj
  simp_rw [fun n => intervalIntegral.integral_finset_sum (f := fun j => u j n) (hi n),
    intervalIntegral.integral_finset_sum hj]
  exact tendsto_finset_sum univ fun j _ => (hu j).limit

theorem pair_integral (hi : Integrable (fun y => p y * q y) (cellSlab d s)) (hs : 0 ≤ s) :
    IntervalIntegrable (pair p q) volume 0 s ∧
      (∫ t in (0 : ℝ)..s, pair p q t) = ∫ y, p y * q y ∂cellSlab d s := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr hi.integral_prod_left,?_⟩
  rw [intervalIntegral.integral_of_le hs,restrict_Ioc_eq_restrict_Icc,integral_prod _ hi]
  rfl

theorem Approx.product {u v : ℕ → ℝ × Cell d → ℝ} {m : Cell d → ℝ}
    (ha : Approx u p m) (hb : Approx v q (fun _ => C))
    (hm : Integrable m (torusVolume d)) (hs : 0 ≤ s) :
    Integrated (fun n => pair (u n) (v n)) (pair p q) s := by
  let μ := cellSlab d s
  have hdom : Integrable (fun y => m y.2 * C) μ :=
    (hm.comp_snd (volume.restrict (Icc 0 s))).mul_const C
  have he (n) : ∀ᵐ y ∂μ, ‖u n y * v n y‖ ≤ m y.2 * C := by
    apply (cellSlab_ac d s).ae_le
    filter_upwards [ha.envelope n,hb.envelope n] with y hy hz
    rw [norm_mul]
    exact mul_le_mul hy hz (norm_nonneg _) ((norm_nonneg _).trans hy)
  have hi (n) : Integrable (fun y => u n y * v n y) μ :=
    hdom.mono' ((ha.seq n).mul (hb.seq n)).aestronglyMeasurable (he n)
  have hj : Integrable (fun y => p y * q y) μ := by
    refine hdom.mono' (ha.measurable.mul hb.measurable).aestronglyMeasurable
      ((cellSlab_ac d s).ae_le ?_)
    filter_upwards [ha.bound,hb.bound] with y hy hz
    rw [norm_mul]
    exact mul_le_mul hy hz (norm_nonneg _) ((norm_nonneg _).trans hy)
  refine ⟨fun n => (pair_integral (hi n) hs).1,(pair_integral hj hs).1,?_⟩
  simp_rw [fun n => (pair_integral (hi n) hs).2,(pair_integral hj hs).2]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hi n).aestronglyMeasurable)
    hdom he ((cellSlab_ac d s).ae_le ?_)
  filter_upwards [ha.limit,hb.limit] with y hy hz
  exact hy.mul hz

end FlowEnergy

end JabinWang
