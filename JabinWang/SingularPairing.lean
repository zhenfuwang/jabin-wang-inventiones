import JabinWang.SingularConvolution
import JabinWang.SmoothReferenceFlux
import JabinWang.EnergyTransport

/-!
# Pairing a singular convolution against smooth periodic tests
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

open FlowEnergy

theorem convolution_measurable (hp : TorusW11 p P) (hm : ∀ j, Measurable (P j))
    (ha : NegSobolev A) (i : ι) : Measurable (kernelConvolution A i p) := by
  obtain ⟨R,_,U,hu,hb⟩ := ha
  have hU (j) := memLp_top_of_bound (μ := torusVolume d)
    (hb i j).1.aestronglyMeasurable R (hb i j).2.2
  have h : kernelConvolution A i p =
      fun x => ∑ j, ∫ y, U i j y * P j (x-y) ∂torusVolume d :=
    funext (potential_formula hp hU (hu i))
  rw [h]
  refine Finset.measurable_sum _ fun j _ => ?_
  have hsub : Measurable (fun z : Cell d × Cell d => z.1 - z.2) := by fun_prop
  exact (((hb i j).1.comp measurable_snd).mul
    ((hm j).comp hsub)).stronglyMeasurable.integral_prod_right'.measurable

theorem slice_bound (hp : Slice p P B C) (ha : NegSobolev A) (hC : 0 ≤ C)
    (i : ι) (x : Cell d) :
    |kernelConvolution A i p x| ≤ negativeNorm A * (d*C) :=
  SingularFlow.convolution_bound hp.toTorusW11 ha hC
    (fun j => ae_of_all _ (hp.bound j)) i x

theorem slice_integrable (hp : Slice p P B C) (ha : NegSobolev A) (hC : 0 ≤ C) (i : ι) :
    Integrable (kernelConvolution A i p) (torusVolume d) :=
  Integrable.of_bound (convolution_measurable hp.toTorusW11 hp.measurable ha i).aestronglyMeasurable
    _ (ae_of_all _ (slice_bound hp ha hC i))

theorem convolution_limit (hp : TorusW11 p P) (ha : NegSobolev A) (i : ι) (x : Cell d) :
    Tendsto (fun n => kernelConvolution A i (smoothSeq volume p n) x) atTop
      (𝓝 (kernelConvolution A i p x)) := by
  rw [hp.convolution_eq]
  exact ((hp.reflect x).tendsto ha i).congr' (Eventually.of_forall fun n => by
    dsimp only
    rw [ha.convolution_test (hp.test n),hp.reflect_smooth x])

/-- The same spatial majorant works for every regularization scale. -/
theorem smooth_bound (hp : Slice p P B C) (ha : NegSobolev A) (hC : 0 ≤ C)
    (i : ι) (n : ℕ) (x : Cell d) :
    |kernelConvolution A i (smoothSeq volume p n) x| ≤ negativeNorm A * (d*C) := by
  have ht := hp.toTorusW11.test n
  apply SingularFlow.convolution_bound ht.w11 ha hC _ i x
  intro j
  rw [hp.toTorusW11.test_grad]
  exact ae_of_all _ (smoothSeq_bound (μ := volume) (f := P j) (C := C) (hp.bound j) n)

theorem pairing_limit (hp : Slice p P B C) (ha : NegSobolev A) (hC : 0 ≤ C)
    (i : ι) (hf : Integrable f (torusVolume d)) (hψ : PeriodicTest ψ) :
    Tendsto (fun n => ∫ x, (f x + kernelConvolution A i (smoothSeq volume p n) x) *
        ψ x ∂torusVolume d) atTop
      (𝓝 (∫ x, (f x + kernelConvolution A i p x) * ψ x ∂torusVolume d)) := by
  let L := negativeNorm A * (d*C)
  refine tendsto_integral_of_dominated_convergence (fun x => (‖f x‖ + L) * |ψ x|) ?_ ?_ ?_ ?_
  · intro n
    have ht := hp.toTorusW11.test n
    have hm := convolution_measurable ht.w11 (fun j => (ht.partial j).1.continuous.measurable) ha i
    exact (hf.aestronglyMeasurable.add hm.aestronglyMeasurable).mul
      hψ.1.continuous.aestronglyMeasurable
  · have hi := hψ.integrable_mul_right (hf.norm.add (integrable_const L))
    have hl : 0 ≤ L := mul_nonneg (negativeNorm_nonneg A) (by positivity)
    simpa only [Pi.add_apply,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) hl)] using hi.abs
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add le_rfl (smooth_bound hp ha hC i n x))) (abs_nonneg _)
  · exact ae_of_all _ fun x => (tendsto_const_nhds.add
      (convolution_limit hp.toTorusW11 ha i x)).mul_const _

end SingularFlow

end JabinWang
