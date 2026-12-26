import JabinWang.SmoothConvolution

/-!
# The action of a singular convolution on Sobolev slices

Test the original distributions against smooth periodic approximations
of the reflected density. Strong cell L¹ convergence of the density and
its first weak derivatives identifies both limits. In particular the
reference PDE is independent of the choice of bounded potentials.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped Topology ENNReal

variable {d : ℕ} {B M : ℝ} {k f : Cell d → ℝ}

private theorem reflect_integral
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ)))
    (hf : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ))) (x : Cell d) :
    (∫ y, k y * f (x - y) ∂torusVolume d) = ∫ y, k (x - y) * f y ∂torusVolume d := by
  have h (b : Fin d → ℤ) :
      Function.Periodic (fun y => k (x - y) * f y) (fun j => (b j : ℝ)) := by
    intro y
    simp only [sub_add_eq_sub_sub, (hp b).sub_eq, hf b y]
  simpa only [sub_sub_cancel] using integral_cell_sub h x

theorem CellLp.tendsto_convolution (hf : CellLp f M)
    (hm : Measurable k) (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ)))
    (hb : ∀ y, |k y| ≤ B) (x : Cell d) :
    Tendsto (fun n => ∫ y, k y * smoothSeq volume f n (x - y) ∂torusVolume d) atTop
      (𝓝 (∫ y, k y * f (x - y) ∂torusVolume d)) := by
  have hk : MemLp (fun y => k (x - y)) ∞ (torusVolume d) :=
    memLp_top_of_bound (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      B (ae_of_all _ fun y => hb _)
  have hper (n) (b : Fin d → ℤ) :
      Function.Periodic (smoothSeq volume f n) (fun j => (b j : ℝ)) :=
    smoothSeq_periodic (hf.periodic b) n
  simp_rw [reflect_integral hp hf.periodic, fun n => reflect_integral hp (hper n)]
  exact ((smoothSeq_torus_L1 hf.local).smul_of_bounded hk).integral

/-- Extend the action by smoothing the density in space. The limit
exists on every Sobolev slice for a distribution of order minus one. -/
noncomputable def kernelConvolution {ι : Type*} (κ : CellAction d ι) (i : ι)
    (r : Cell d → ℝ) (x : Cell d) : ℝ :=
  limUnder atTop fun n => κ i (fun y => smoothSeq volume r n (x - y))

variable {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {q : ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {r : ℝ → Cell d → ℝ}

/-- Both distributional convolutions converge, including at individual
spatial positions. Only the time slice must satisfy the Sobolev data. -/
theorem KernelSplit.convolution_limits (h : KernelSplit κ W U B)
    (hr : SpatialSobolev (r q) (P q) M) (x : Cell d) :
    (∀ i, Tendsto (fun n => κ i (fun y => smoothSeq volume (r q) n (x - y))) atTop
      (𝓝 ((∫ y, U i y * r q (x - y) ∂torusVolume d) +
        ∑ j, ∫ y, W i j y * (P q).grad j (x - y) ∂torusVolume d))) ∧
    Tendsto (fun n => kernelDiv κ () (fun y => smoothSeq volume (r q) n (x - y))) atTop
      (𝓝 (meanDivergence U P q x)) := by
  have hd (n j) : cellPartial j (smoothSeq volume (r q) n) =
      smoothSeq volume ((P q).grad j) n := funext ((hr.weak.1 j).smoothSeq hr.density.local n)
  have hp (n) := hr.approximation.1 n
  constructor
  · intro i
    simp only [fun n => h.action i _ ((hp n).reflect x), fun n => cellPartial_reflect (hp n),
      hd, mul_neg, integral_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact (hr.density.tendsto_convolution (h.vector_meas i) (h.vector_per i)
      (h.vector_bound i) x).add (tendsto_finset_sum _ fun j _ =>
        (hr.grad j).tendsto_convolution (h.matrix_meas i j) (h.matrix_per i j)
          (h.matrix_bound i j) x)
  · simp only [fun n => h.divergence _ ((hp n).reflect x), fun n => cellPartial_reflect (hp n),
      hd, mul_neg, integral_neg, Finset.sum_neg_distrib, neg_neg, meanDivergence]
    exact tendsto_finset_sum _ fun j _ =>
      (hr.grad j).tendsto_convolution (h.vector_meas j) (h.vector_per j) (h.vector_bound j) x

theorem KernelSplit.convolution_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : KernelSplit κ W U B) (hr : SpatialSobolev (r q) (P q) M) (e : Fin d → E) (x : Cell d) :
    (∑ i, kernelConvolution κ i (r q) x • e i) = meanVelocity W U r P e q x ∧
      kernelConvolution (kernelDiv κ) () (r q) x = meanDivergence U P q x := by
  obtain ⟨hv, hd⟩ := h.convolution_limits hr x
  exact ⟨Finset.sum_congr rfl fun i _ => congrArg (· • e i) (hv i).limUnder_eq, hd.limUnder_eq⟩

end JabinWang
