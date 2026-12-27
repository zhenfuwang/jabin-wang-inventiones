import JabinWang.RelativeKernel
import JabinWang.InviscidCanonical
import JabinWang.InviscidRepresentative

/-!
# Distributional convolution with first order reference slices
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace SingularFlow
open Inviscid

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {κ : KernelDistribution d}
  {s t T τ σ c b B C B' C' M L : ℝ}
  {r v : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p q : Cell d → ℝ} {P Q V W : Fin d → Cell d → ℝ}

/-- The velocity on a spatial slice is given by integrals of bounded
potentials against reflected weak gradients. -/
theorem potential_formula {V : Fin d → Cell d → ℝ} {i : ι} (hp : TorusW11 p P)
    (hv : ∀ j, MemLp (V j) ∞ (torusVolume d))
    (he : ∀ φ, PeriodicTest φ → A i φ =
      -(∑ j, ∫ x, V j x * cellPartial j φ x ∂torusVolume d)) (x : Cell d) :
    kernelConvolution A i p x =
      ∑ j, ∫ y, V j y * P j (x-y) ∂torusVolume d := by
  rw [hp.convolution_eq,sobolevAction,((hp.reflect x).by_parts hv he).limUnder_eq]
  simp only [mul_neg,integral_neg,sum_neg_distrib,neg_neg]

theorem convolution_bound (hp : TorusW11 p P) (ha : NegSobolev A) (hC : 0 ≤ C)
    (hb : ∀ j, ∀ᵐ x ∂torusVolume d, |P j x| ≤ C) (i : ι) (x : Cell d) :
    |kernelConvolution A i p x| ≤ negativeNorm A * (d*C) := by
  have ht := hp.reflect x
  rw [hp.convolution_eq]
  apply le_of_tendsto (ht.tendsto ha i).abs
  refine Eventually.of_forall fun n => (ha.test_bound i (ht.test n)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (negativeNorm_nonneg A)
  refine (sum_le_sum (s := univ) (g := fun _ => C) fun j _ => ?_).trans_eq (by simp)
  have hz : ∀ᵐ y ∂volume, ‖-P j (x-y)‖ ≤ C := by
    simpa only [norm_neg,Real.norm_eq_abs] using
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
        (periodic_ae_bound (hp.periodic_grad j) (hb j))
  rw [ht.test_grad]
  have hs := (smoothSeq_torus_L1 (ht.local_grad j)).terms n
  refine (integral_mono ((hs.integrable le_rfl).norm) (integrable_const C)
    (fun y => smoothSeq_bound_of_ae hC hz n y)).trans_eq ?_
  simp

theorem canonical_gradient (hp : TorusW11 (r t) P) (j : Fin d) :
    canonicalGrad r t j =ᵐ[volume] P j :=
  WeakPartial.partialVersion_eq (F := r) (s := t)
    ((hp.weak j).weak_L1 hp.periodic hp.integrable (hp.periodic_grad j) (hp.integrable_grad j))
    hp.locally_integrable (hp.local_grad j)

/-- No measurable choice of the derivative witnesses is assumed in
the time-dependent Sobolev hypothesis. -/
theorem convolution_top (hr : W1Reference r T c B C) (ha : NegSobolev A) (i : ι) :
    MemLp (fun z : ℝ × Cell d => kernelConvolution A i (r z.1) z.2) ∞ (cellSlab d T) := by
  refine memLp_top_of_bound ?_ (negativeNorm A * (d*C)) ?_
  · obtain ⟨R,_,U,hu,hb⟩ := ha
    let g := fun z : ℝ × Cell d =>
      ∑ j, ∫ y, U i j y * canonicalGrad r z.1 j (z.2-y) ∂torusVolume d
    have hm : Measurable g := by
      refine Finset.measurable_sum _ fun j _ => ?_
      have h : Measurable (fun z : (ℝ × Cell d) × Cell d => (z.1.1,z.1.2-z.2)) := by fun_prop
      exact (((hb i j).1.comp measurable_snd).mul
        ((canonicalGrad_measurable hr.measurable j).comp h)).stronglyMeasurable.integral_prod_right'.measurable
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr.spatial] with z hz
    obtain ⟨G,hG,_⟩ := hz.gradient
    have hU (j) := memLp_top_of_bound (μ := torusVolume d)
      (hb i j).1.aestronglyMeasurable R (hb i j).2.2
    rw [potential_formula hG hU (hu i)]
    refine sum_congr rfl fun j _ => integral_congr_ae ?_
    have he := (Measure.measurePreserving_sub_left volume z.2).quasiMeasurePreserving.ae
      (canonical_gradient hG j)
    filter_upwards [ae_restrict_of_ae he] with x hx
    exact congrArg (U i j x * ·) hx
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr.spatial] with z hz
    obtain ⟨G,hG,hb⟩ := hz.gradient
    exact convolution_bound hG ha hr.gradient_nonneg hb i z.2

/-- For a time-parametrized Sobolev family with a specified measurable
gradient the convolution is measurable everywhere. -/
theorem measurable_convolution {g : ℝ → Fin d → Cell d → ℝ}
    (hr : ∀ t, TorusW11 (r t) (g t))
    (hm : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2))
    (ha : NegSobolev A) (i : ι) :
    Measurable (fun z : ℝ × Cell d => kernelConvolution A i (r z.1) z.2) := by
  obtain ⟨R,_,U,hu,hb⟩ := ha
  have hU (j) := memLp_top_of_bound (μ := torusVolume d)
    (hb i j).1.aestronglyMeasurable R (hb i j).2.2
  simp_rw [potential_formula (hr _) hU (hu i)]
  refine Finset.measurable_sum _ fun j _ => ?_
  have h : Measurable (fun z : (ℝ × Cell d) × Cell d => (z.1.1,z.1.2-z.2)) := by fun_prop
  exact (((hb i j).1.comp measurable_snd).mul
    ((hm j).comp h)).stronglyMeasurable.integral_prod_right'.measurable

theorem velocity_eq (he : Orthonormal ℝ e) (F : Cell d → E) (κ : KernelDistribution d)
    (r : ℝ → Cell d → ℝ) (t : ℝ) (j : Fin d) (x : Cell d) :
    torusVelocity κ F r e t j x = ⟪F x,e j⟫ + kernelConvolution κ j (r t) x := by
  simp [torusVelocity,inner_add_left,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp he]

theorem velocity_integrable (hr : W1Reference r T c B C) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : NegSobolev κ) (j : Fin d) :
    Integrable (fun z : ℝ × Cell d => torusVelocity κ F r e z.1 j z.2) (cellSlab d T) := by
  simp_rw [velocity_eq he]
  exact ((hF.distributional.tests.integrable_inner measurable_id j).comp_snd
    (volume.restrict (Icc 0 T))).add ((convolution_top hr hk j).integrable le_top)

noncomputable def flux (κ : KernelDistribution d) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ : ℝ) (ψ : Cell d → ℝ) (t : ℝ) :=
  cellFluxAction (r t) (torusVelocity κ F r e t) σ ψ

theorem flux_integrable (hr : W1Reference r T c B C) (hT : 0 ≤ T) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : NegSobolev κ) (hψ : PeriodicTest ψ) (σ : ℝ) :
    IntervalIntegrable (flux κ F r e σ ψ) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  unfold IntegrableOn flux cellFluxAction
  refine integrable_finset_sum univ fun j _ => ?_
  have hi := ((velocity_integrable hr he hF hk j).mul_of_top_right hr.cell_top).mul_of_top_left
    (W1Reference.test_top (hψ.partial j) T)
  have hu := (hr.cell_top.integrable le_top).mul_of_top_left
    (W1Reference.test_top ((hψ.partial j).partial j) T)
  exact hi.integral_prod_left.add (hu.integral_prod_left.const_mul σ)

end SingularFlow

end JabinWang
