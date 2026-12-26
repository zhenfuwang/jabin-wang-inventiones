import JabinWang.SmoothDistribution
import JabinWang.SobolevConvolution

/-!
# Reflected W^{1,1} tests and the distributional convolution

The convolution appearing in the weak mean-field equation is the
Sobolev action on a reflected translate. Reflection changes the sign
of each first derivative and commutes with our even mollifier.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ} {p : Cell d → ℝ} {G : Fin d → Cell d → ℝ}

private theorem reflect_integrable (hp : LocallyIntegrable p volume) (x : Cell d) :
    Integrable (fun y => p (x - y)) (torusVolume d) := by
  let S : Set (Cell d) := univ.pi (fun _ => Ico (0 : ℝ) 1)
  have hs : S ⊆ Icc (0 : Cell d) 1 := fun _ hy =>
    ⟨fun j => (hy j trivial).1, fun j => (hy j trivial).2.le⟩
  have he : MeasurableEmbedding (x - ·) :=
    (Homeomorph.subLeft x).isClosedEmbedding.measurableEmbedding
  have ht := (Measure.measurePreserving_sub_left volume x).restrict_image_emb he S
  have hi := hp.integrableOn_isCompact ((isCompact_Icc (a := (0 : Cell d)) (b := 1)).image
    (continuous_const.sub continuous_id : Continuous (fun y => x - y)))
  exact (ht.integrable_comp_emb he).mpr (hi.mono_set (image_mono hs))

namespace TorusW11

theorem reflect (h : TorusW11 p G) (x : Cell d) :
    TorusW11 (fun y => p (x - y)) (fun j y => -G j (x - y)) := by
  refine ⟨fun b y => ?_, reflect_integrable h.locally_integrable x, fun j b y => ?_,
    fun j => (reflect_integrable (h.local_grad j) x).neg, ?_⟩
  · simp only [sub_add_eq_sub_sub, (h.periodic b).sub_eq]
  · simp only [sub_add_eq_sub_sub, (h.periodic_grad j b).sub_eq]
  intro j ψ hψ
  have he (b : Fin d → ℤ) :
      Function.Periodic (fun y => G j y * ψ (x - y)) (fun i => (b i : ℝ)) := by
    intro y
    simp only [h.periodic_grad j b y, sub_add_eq_sub_sub, (hψ.2 b).sub_eq]
  have he' (b : Fin d → ℤ) :
      Function.Periodic (fun y => p y * cellPartial j ψ (x - y)) (fun i => (b i : ℝ)) := by
    intro y
    simp only [h.periodic b y, sub_add_eq_sub_sub, ((hψ.partial j).2 b).sub_eq]
  have ht := h.weak j _ (hψ.reflect x)
  rw [cellPartial_reflect hψ x, ← integral_cell_sub he x] at ht
  simp only [sub_sub_cancel, mul_neg, integral_neg, neg_neg] at ht
  rw [← integral_cell_sub he' x] at ht
  simp only [sub_sub_cancel] at ht
  simp only [neg_mul, integral_neg, ht]

theorem reflect_smooth (h : TorusW11 p G) (x : Cell d) (n : ℕ) :
    smoothSeq volume (fun z => p (x - z)) n = fun y => smoothSeq volume p n (x - y) := by
  funext y
  have hr := h.reflect x
  rw [smoothSeq_eq_torus hr.integrable hr.periodic, smoothSeq_eq_torus h.integrable h.periodic]
  have he (b : Fin d → ℤ) : Function.Periodic
      (fun z => p (x - z) * torusMollifier d n (z - y)) (fun i => (b i : ℝ)) := by
    intro z
    simp only [sub_add_eq_sub_sub, (h.periodic b).sub_eq, add_sub_right_comm,
      (torusMollifier_test d n).2 b (z - y)]
  rw [← integral_cell_sub he x]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [sub_sub_cancel, show x - z - y = -(z - (x - y)) by abel, torusMollifier_neg]

theorem convolution_eq (h : TorusW11 p G) {ι : Type*} (A : CellAction d ι) (a : ι)
    (x : Cell d) :
    kernelConvolution A a p x = sobolevAction A a (fun y => p (x - y)) := by
  simp only [kernelConvolution, sobolevAction, h.reflect_smooth x]

end TorusW11

theorem BoundedActionConvergence.convolution {ι : Type*} {A : CellAction d ι}
    {F : ℕ → CellAction d ι} (h : BoundedActionConvergence F A) (hp : TorusW11 p G)
    (a : ι) (x : Cell d) :
    Tendsto (fun n => kernelConvolution (F n) a p x) atTop (𝓝 (kernelConvolution A a p x)) := by
  simp only [hp.convolution_eq]
  exact h.sobolev (hp.reflect x) a

end JabinWang
