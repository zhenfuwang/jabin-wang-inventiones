import JabinWang.DivergenceSize
import JabinWang.MeanWeakDivergence
import JabinWang.ReferenceSource
import JabinWang.FluxParts
import JabinWang.TorusTimeEquation

/-!
# Equation (2) in divergence form on the torus

The flux uses the original kernel acting on the density by convolution.
Neither the spatial gradient nor the Hessian appears in the weak equation.
Sobolev data identify the distributional divergence on good time slices.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The velocity in the one-particle equation in coordinates. -/
noncomputable def torusVelocity (κ : KernelDistribution d) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (q : ℝ) (j : Fin d) (x : Cell d) : ℝ :=
  ⟪F x + ∑ i, kernelConvolution κ i (r q) x • e i, e j⟫

/-- Distributional transport and diffusion on a half-open cell. The
temporal test vanishes at the terminal time and includes the initial trace. -/
def TorusFluxEquation (κ : KernelDistribution d) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ t : ℝ) : Prop :=
  ∀ ψ : Cell d → ℝ, PeriodicTest ψ →
    ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η t = 0 →
      (∫ s in (0 : ℝ)..t, ((∫ x, r s x * ψ x ∂torusVolume d) -
        (∫ x, r 0 x * ψ x ∂torusVolume d)) * deriv η s) =
      -(∫ s in (0 : ℝ)..t, cellFluxAction (r s) (torusVelocity κ F r e s) σ ψ * η s)

variable {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {F : Cell d → E} {f : Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d} {e : Fin d → E}
  {σ K t q c M : ℝ}

/-- The weak divergence of the total velocity includes the convolution
with the distributional divergence of the kernel. -/
theorem KernelSplit.velocity_divergence (hk : KernelSplit κ W U K)
    (hr : SpatialSobolev (r q) (P q) M) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) :
    let v := torusVelocity κ F r e q
    let g := fun x => f x + kernelConvolution (kernelDiv κ) () (r q) x
    (∀ i, Integrable (v i) (torusVolume d)) ∧ Integrable g (torusVolume d) ∧
      ∀ ψ, PeriodicTest ψ → (∫ x, g x * ψ x ∂torusVolume d) =
        -(∑ i, ∫ x, v i x * cellPartial i ψ x ∂torusVolume d) := by
  intro v g
  obtain ⟨hv, hd⟩ := hk.mean_slice_integrable hr he
  have hf : Integrable f (torusVolume d) := hF.div_mem.integrable (by simp)
  have hi (i) : Integrable (fun x => ⟪F x, e i⟫) (torusVolume d) :=
    hF.distributional.tests.integrable_inner measurable_id i
  have ha (i x) : v i x = ⟪F x, e i⟫ + ⟪meanVelocity W U r P e q x, e i⟫ := by
    simp only [v, torusVelocity, (hk.convolution_eq hr e x).1, inner_add_left]
  have hb (x) : g x = f x + meanDivergence U P q x :=
    congrArg (f x + ·) (hk.convolution_eq hr e x).2
  refine ⟨fun i => ((hi i).add (hv i)).congr (ae_of_all _ fun x => (ha i x).symm),
    (hf.add hd).congr (ae_of_all _ fun x => (hb x).symm), ?_⟩
  intro ψ hψ
  simp only [ha, hb, add_mul]
  rw [integral_add (hψ.integrable_mul_right hf) (hψ.integrable_mul_right hd),
    hF.distributional.externalField.divergence _ hψ, hk.mean_weak_divergence hr he hψ,
    ← neg_add]
  apply congrArg Neg.neg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_add ((hψ.partial i).integrable_mul_right (hi i))
      ((hψ.partial i).integrable_mul_right (hv i))).symm

theorem KernelSplit.source_pairing (hk : KernelSplit κ W U K)
    (hr : SpatialSobolev (r q) (P q) M) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (σ : ℝ) {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) :
    cellFluxAction (r q) (torusVelocity κ F r e q) σ ψ =
      ∫ x, referenceSource κ F f r P e σ q x * ψ x ∂torusVolume d := by
  obtain ⟨hv, hf, hd⟩ := hk.velocity_divergence hr he hF
  exact hr.flux_pairing hv hf hd σ hψ

/-- The source has periodic, integrable representatives at good times. -/
theorem KernelSplit.source_slice (hk : KernelSplit κ W U K)
    (hr : SpatialSobolev (r q) (P q) M) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (σ : ℝ) :
    (∀ b : Fin d → ℤ, Function.Periodic (referenceSource κ F f r P e σ q)
      (fun j => (b j : ℝ))) ∧ Integrable (referenceSource κ F f r P e σ q) (torusVolume d) := by
  obtain ⟨hv, hf, _⟩ := hk.velocity_divergence hr he hF
  refine ⟨fun b x => ?_, hr.flux_source_integrable hv hf σ⟩
  have hgrad (i) (y : Cell d) :
      (P q).grad i (y + fun j => (b j : ℝ)) = (P q).grad i y := (hr.grad i).periodic b y
  have hhess (i) (y : Cell d) :
      (P q).hess i (y + fun j => (b j : ℝ)) = (P q).hess i y := (hr.hess i).periodic b y
  simp only [referenceSource, fun z => (hk.convolution_eq hr e z).1,
    fun z => (hk.convolution_eq hr e z).2, meanVelocity, meanDivergence,
    add_sub_right_comm, hr.density.periodic b _, hgrad, hhess, hF.periodic b x, hF.div_periodic b x]

/-- In the time equation on the cell, the two forms of the right hand
side agree at almost every time for every periodic spatial test. -/
theorem torusFlux_iff_time (ht : 0 ≤ t) (hk : KernelSplit κ W U K)
    (hr : SobolevSlab r P t c M) (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) :
    TorusFluxEquation κ F r e σ t ↔ TorusTimeEquation r (referenceSource κ F f r P e σ) t := by
  have heq (ψ) (hψ : PeriodicTest ψ) (η : ℝ → ℝ) :
      (∫ s in (0 : ℝ)..t, cellFluxAction (r s) (torusVelocity κ F r e s) σ ψ * η s) =
      (∫ s in (0 : ℝ)..t,
        (∫ x, referenceSource κ F f r P e σ s x * ψ x ∂torusVolume d) * η s) := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hr.spatial] with s hs
    rw [hk.source_pairing hs he hF σ hψ]
  constructor
  · intro h ψ hψ η hη hend
    rw [← heq ψ hψ η]
    exact h ψ hψ η hη hend
  · intro h ψ hψ η hη hend
    rw [heq ψ hψ η]
    exact h ψ hψ η hη hend

/-- Equivalence of (2) on the torus with the expanded equation on the
cover. Only the initial trace and the good slices must be periodic. -/
theorem torusFlux_iff_referenceTime (ht : 0 ≤ t) (hk : KernelSplit κ W U K)
    (hr : SobolevSlab r P t c M) (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic (r 0) (fun j => (b j : ℝ)))
    (hi : Integrable (r 0) (torusVolume d)) :
    TorusFluxEquation κ F r e σ t ↔ ReferenceTimeEquation r (referenceSource κ F f r P e σ) t := by
  rw [torusFlux_iff_time ht hk hr he hF]
  have hd := hr.spatial.mono fun _ hs => And.intro hs.density.periodic hs.density.first.1
  have hg := hr.spatial.mono fun _ hs => hk.source_slice hs he hF σ
  exact ⟨fun h => h.toCover ht hp hi hd hg, fun h => TorusTimeEquation.ofCover h ht hp hi hd hg⟩

end JabinWang
