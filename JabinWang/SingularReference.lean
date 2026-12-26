import JabinWang.BoundedTransport
import JabinWang.SmoothConvolution

/-!
# Equation (2) for a negative Sobolev kernel

The external divergence is specified weakly, with an essential bound.
A bounded version is used in both evolution equations. The reference
velocity, its divergence and the Laplacian are fixed by the spatial data.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A periodic external field and a weak divergence on the torus. -/
structure ExternalField (F : Cell d → E) (f : Cell d → ℝ) (e : Fin d → E) (D : ℝ) : Prop where
  measurable : StronglyMeasurable F
  periodic : ∀ b : Fin d → ℤ, Function.Periodic F (fun j => (b j : ℝ))
  div_measurable : Measurable f
  div_bound : ∀ᵐ x ∂volume, |f x| ≤ D
  divergence : ∀ φ, PeriodicTest φ →
    (∫ x, f x * φ x ∂torusVolume d) =
      -(∑ j, ∫ x, ⟪F x, e j⟫ * cellPartial j φ x ∂torusVolume d)

/-- Choose a pointwise bounded divergence without changing its distribution. -/
noncomputable def boundedDiv (f : Cell d → ℝ) (D : ℝ) (x : Cell d) : ℝ :=
  max (-D) (min D (f x))

variable {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {D : ℝ}

theorem boundedDiv_bound (f : Cell d → ℝ) (hD : 0 ≤ D) (x : Cell d) :
    |boundedDiv f D x| ≤ D :=
  abs_le.mpr ⟨le_max_left _ _, max_le ((neg_nonpos.mpr hD).trans hD) (min_le_left _ _)⟩

theorem ExternalField.boundedDiv_eq (h : ExternalField F f e D) :
    boundedDiv f D =ᵐ[volume] f := by
  filter_upwards [h.div_bound] with x hx
  rw [boundedDiv, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

/-- Use the same convolution convention in both equations. -/
noncomputable def singularReference (F : Cell d → E) (f : Cell d → ℝ) (D : ℝ)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (r a : ℝ → Cell d → ℝ) (P : ℝ → InteractionFields (Cell d) d) (e : Fin d → E) :
    ReferenceEquation (Cell d) E where
  dt := a
  lap s x := ∑ j, (P s).hess (finProdFinEquiv (j, j)) x
  divF _ := boundedDiv f D
  divMean := meanDivergence U P
  drift s x := F x + meanVelocity W U r P e s x

private theorem measurable_convolution {u : Cell d → ℝ} {g : ℝ × Cell d → ℝ}
    (hu : Measurable u) (hg : Measurable g) :
    Measurable (fun z : ℝ × Cell d => ∫ y, u y * g (z.1, z.2 - y) ∂torusVolume d) := by
  have hm : Measurable (fun z : (ℝ × Cell d) × Cell d => (z.1.1, z.1.2 - z.2)) := by fun_prop
  exact ((hu.comp measurable_snd).mul (hg.comp hm)).stronglyMeasurable.integral_prod_right'.measurable

variable {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {r a : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d} {t σ K M c : ℝ}

theorem KernelSplit.drift_measurable (hk : KernelSplit κ W U K) (hF : ExternalField F f e D)
    (hr : Measurable (Function.uncurry r))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2)) :
    StronglyMeasurable (Function.uncurry (singularReference F f D W U r a P e).drift) := by
  refine (hF.measurable.comp_measurable (measurable_snd (α := ℝ))).add ?_
  let b := fun (i : Fin d) (z : ℝ × Cell d) =>
    ((∫ y, U i y * r z.1 (z.2 - y) ∂torusVolume d) +
      ∑ j, ∫ y, W i j y * (P z.1).grad j (z.2 - y) ∂torusVolume d) • e i
  have hb (i : Fin d) (_ : i ∈ Finset.univ) : StronglyMeasurable (b i) :=
    ((measurable_convolution (hk.vector_meas i) hr).add
      (Finset.measurable_sum _ fun j _ => measurable_convolution (hk.matrix_meas i j)
        (hg j))).stronglyMeasurable.smul stronglyMeasurable_const
  have hs := Finset.stronglyMeasurable_sum Finset.univ hb
  rw [show (∑ i, b i) = Function.uncurry (meanVelocity W U r P e) by
    funext z; rw [Finset.sum_apply]; rfl] at hs
  exact hs

/-- Transfer the PDE to the bounded representative of the divergence.
The bound on the external field is only used for the transport estimate. -/
theorem KernelSplit.slicedEquation (hk : KernelSplit κ W U K) (he : Orthonormal ℝ e)
    (hF : ExternalField F f e D) (hD : 0 ≤ D)
    (hb : ∃ B : ℝ, ∀ᵐ x ∂volume, ‖F x‖ ≤ B)
    (hr : SobolevSlab r P t c M) (hM : 0 ≤ M)
    (ha : Measurable (Function.uncurry a))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (heq : ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
      a q x + ((∑ j, ⟪F x + meanVelocity W U r P e q x, e j⟫ * (P q).grad j x) +
        r q x * (f x + meanDivergence U P q x)) =
        σ * ∑ j, (P q).hess (finProdFinEquiv (j, j)) x) :
    SlicedEquation r P (singularReference F f D W U r a P e) e σ t := by
  refine ⟨ae_of_all _ fun _ => ae_of_all _ fun _ => rfl, ?_, ?_, ha,
    Finset.measurable_sum Finset.univ (fun j _ => hh (finProdFinEquiv (j, j))), ?_, ?_, ?_⟩
  · filter_upwards [heq] with q hq
    filter_upwards [hq, hF.boundedDiv_eq] with x hx hf
    simpa only [referenceTransport, singularReference, hf] using hx
  · exact hk.bounded_transport he hr hM (F := F) (D := D) (ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun _ => rfl) hb (fun _ _ => boundedDiv_bound f hD)
  · exact (measurable_const.max (measurable_const.min hF.div_measurable)).comp measurable_snd
  · exact Finset.measurable_sum Finset.univ fun j _ => measurable_convolution (hk.vector_meas j) (hg j)
  · intro j
    exact ((hk.drift_measurable (a := a) hF hr.measurable hg).inner
      (stronglyMeasurable_const (b := e j))).measurable

end JabinWang
