import JabinWang.KernelDecomposition
import JabinWang.TranslatedColumn

/-!
# Kernel fields for the reference equation

Use the same decomposition for the particle equation, the reference
convolution and the column cancellation. Only the derivatives of the
reference solution are supplied as spatial data.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K T c M : ℝ}
  {P Q : ℝ → InteractionFields (Cell d) d} {r : ℝ → Cell d → ℝ}

noncomputable def kernelMatrix (h : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :=
  (kernel_decomposition h hd).choose

noncomputable def kernelVector (h : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :=
  (kernel_decomposition h hd).choose_spec.choose

theorem kernelSplit_chosen (h : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    KernelSplit κ (kernelMatrix h hd) (kernelVector h hd) (4 * kernelNorm κ) :=
  (kernel_decomposition h hd).choose_spec.choose_spec

/-- Evaluate both potentials at relative positions, including self-interactions. -/
noncomputable def kernelFields (W : Fin d → Fin d → Cell d → ℝ)
    (U : Fin d → Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (H : ℝ → Fin (d * d) → Cell d → ℝ) (s : ℝ) : InteractionFields (Cell d) d :=
  ⟨translatedMatrix W, fun j x y => U j (x - y), g s, H s⟩

theorem KernelSplit.bounds (h : KernelSplit κ W U K) (hr : SobolevSlab r P T c M)
    (hW : ∀ s, (P s).V = translatedMatrix W)
    (hU : ∀ s, (P s).U = fun j x y => U j (x - y)) : PotentialBounds P T K := by
  have hm (s) : ∀ k, Measurable (Function.uncurry ((P s).V k)) := by
    rw [hW]
    exact translatedMatrix_measurable h.matrix_meas
  have hb (s) : ∀ k x y, |(P s).V k x y| ≤ K := by
    rw [hW]
    exact translatedMatrix_bound h.matrix_bound
  refine ⟨fun s _ => hm s, fun s _ => hb s, ?_, ?_, ?_⟩
  · intro s _ j
    rw [hU]
    exact (h.vector_meas j).comp (measurable_fst.sub measurable_snd)
  · intro s _ j x y
    rw [hU]
    exact h.vector_bound j _
  · filter_upwards [hr.spatial] with s hs
    apply hs.column (hm s) (hb s)
    rw [hW]
    exact translated_double_divergence h.matrix_meas h.matrix_per h.matrix_bound h.double

/-- The distributional divergence of the mean field, evaluated by
moving one derivative onto the reference solution. -/
noncomputable def meanDivergence (U : Fin d → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (s : ℝ) (x : Cell d) : ℝ :=
  ∑ j, ∫ y, U j y * (P s).grad j (x - y) ∂torusVolume d

theorem SobolevFields.meanDivergence_eq (h : SobolevFields P Q T M) (U : Fin d → Cell d → ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), meanDivergence U Q s = meanDivergence U P s := by
  filter_upwards [h.grad_eq] with s hs
  funext x
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae
    ((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae (hs j))] with y hy
  exact congrArg (U j y * ·) hy

end JabinWang
