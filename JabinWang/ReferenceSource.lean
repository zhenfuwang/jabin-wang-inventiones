import JabinWang.MaterialEquation
import JabinWang.SobolevConvolution
import JabinWang.SobolevDensity

/-!
# The time source in equation (2)

Specify the equation directly on product tests using the kernel
convolutions. The potential representation gives a jointly measurable
version of the source, even on exceptional time slices.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The right hand side for the time derivative, with the spatial
divergence expanded and the convolutions defined by smooth limits. -/
noncomputable def referenceSource (κ : KernelDistribution d) (F : Cell d → E) (f : Cell d → ℝ)
    (r : ℝ → Cell d → ℝ) (P : ℝ → InteractionFields (Cell d) d) (e : Fin d → E)
    (σ q : ℝ) (x : Cell d) : ℝ :=
  σ * (∑ j, (P q).hess (finProdFinEquiv (j, j)) x) -
    ((∑ j, ⟪F x + ∑ i, kernelConvolution κ i (r q) x • e i, e j⟫ * (P q).grad j x) +
      r q x * (f x + kernelConvolution (kernelDiv κ) () (r q) x))

/-- A measurable version in terms of the two bounded potentials. -/
noncomputable def splitSource (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (F : Cell d → E) (f : Cell d → ℝ) (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (e : Fin d → E) (σ q : ℝ) (x : Cell d) : ℝ :=
  σ * (∑ j, (P q).hess (finProdFinEquiv (j, j)) x) -
    ((∑ j, ⟪F x + meanVelocity W U r P e q x, e j⟫ * (P q).grad j x) +
      r q x * (f x + meanDivergence U P q x))

variable {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {F : Cell d → E} {f : Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d} {e : Fin d → E}
  {σ K t c M D : ℝ}

theorem KernelSplit.measurable_source (hk : KernelSplit κ W U K) (hF : ExternalField F f e D)
    (hm : Measurable (Function.uncurry r))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2)) :
    Measurable (Function.uncurry (splitSource W U F f r P e σ)) := by
  have hd := hk.drift_measurable (a := 0) hF hm hg
  exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ =>
    hh (finProdFinEquiv (j, j)))).sub
    ((Finset.measurable_sum Finset.univ fun j _ =>
      (hd.inner (stronglyMeasurable_const (b := e j))).measurable.mul (hg j)).add
        (hm.mul ((hF.div_measurable.comp measurable_snd).add
          (meanDivergence_measurable hk.vector_meas hg))))

theorem KernelSplit.source_eq (hk : KernelSplit κ W U K) (h : SobolevSlab r P t c M) :
    ∀ᵐ q ∂volume.restrict (Icc 0 t),
      splitSource W U F f r P e σ q = referenceSource κ F f r P e σ q := by
  filter_upwards [h.spatial] with q hq
  funext x
  obtain ⟨hv, hd⟩ := hk.convolution_eq hq e x
  simp only [splitSource, referenceSource, hv, hd]

theorem ReferenceTimeEquation.split (h : ReferenceTimeEquation r (referenceSource κ F f r P e σ) t)
    (ht : 0 ≤ t) (hk : KernelSplit κ W U K) (hr : SobolevSlab r P t c M) :
    ReferenceTimeEquation r (splitSource W U F f r P e σ) t := by
  intro ψ hψ hc η hη hend
  rw [h ψ hψ hc η hη hend]
  apply congrArg Neg.neg
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
  filter_upwards [hk.source_eq (F := F) (f := f) (e := e) (σ := σ) hr] with q hq
  rw [hq]

end JabinWang
