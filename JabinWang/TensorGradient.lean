import JabinWang.TensorPartial
import JabinWang.ScoreBound

/-!
# The gradient of the time-dependent reference product

On each good slice the product times the canonical reference score is
a genuine joint gradient in the sense of Definition 2. In particular
a comparison of gradients in configuration volume compares actual
distributional derivatives.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {r : ℝ → Cell d → ℝ} {t s c M : ℝ}

noncomputable def tensorFlow (N : ℕ) (r : ℝ → Cell d → ℝ) (s : ℝ) :=
  productDensity N (r s)

noncomputable def tensorGradient (N : ℕ) (e : Fin d → E) (r : ℝ → Cell d → ℝ)
    (i : Fin N) (z : ℝ × (Fin N → Cell d)) : E :=
  tensorFlow N r z.1 z.2 • canonicalScore N e r i z

theorem tensorFlow_measurable (N : ℕ) (hm : Measurable (Function.uncurry r)) :
    Measurable (Function.uncurry (tensorFlow N r)) :=
  Finset.measurable_prod (f := fun i (z : ℝ × (Fin N → Cell d)) => r z.1 (z.2 i)) Finset.univ
    fun i _ => hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem tensorFlow_nonneg (N : ℕ) (hr : ∀ᵐ y ∂torusVolume d, 0 ≤ r s y) :
    ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ tensorFlow N r s x := by
  have he (i : Fin N) := (measurePreserving_eval (fun _ : Fin N => torusVolume d)
    i).quasiMeasurePreserving.ae hr
  filter_upwards [ae_all_iff.mpr he] with x hx
  unfold tensorFlow productDensity
  exact Finset.prod_nonneg fun i _ => hx i

theorem tensorGradient_inner (he : Orthonormal ℝ e) (i : Fin N) (j : Fin d)
    (hp : ∀ᵐ y ∂torusVolume d, 0 < r s y) :
    (fun x => ⟪tensorGradient N e r i (s, x), e j⟫) =ᵐ[Measure.pi fun _ => torusVolume d]
      tensorPartial (r s) (canonicalGrad r s j) i := by
  filter_upwards [(measurePreserving_eval (fun _ : Fin N => torusVolume d)
    i).quasiMeasurePreserving.ae hp] with x hx
  rw [tensorGradient, real_inner_smul_left, real_inner_comm (e j)]
  have hscore : ⟪e j, canonicalScore N e r i (s, x)⟫ =
      canonicalGrad r s j (x i) / r s (x i) :=
    he.inner_right_fintype (fun l => canonicalGrad r s l (x i) / r s (x i)) j
  rw [hscore, tensorFlow, ← product_at (r s) x i, tensorPartial]
  have hne : r s (x i) ≠ 0 := hx.ne'
  field_simp

theorem CanonicalPartials.tensor_joint (hs : CanonicalPartials r t c)
    (he : Orthonormal ℝ e) (hc : 0 < c) (N : ℕ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient (tensorFlow N r) (tensorGradient N e r) e s := by
  filter_upwards [hs.spatial, hs.lower] with s hσ hρ
  intro i j φ hφ
  have hw : TorusPartial (r s) (canonicalGrad r s j) j :=
    (hσ.2 j).2
  have hp : ∀ᵐ y ∂torusVolume d, 0 < r s y :=
    hρ.mono fun _ hx => hc.trans_le hx
  refine (hw.tensor hσ.1 (hσ.2 j).1 i hφ).trans ?_
  exact congrArg Neg.neg (integral_congr_ae
    ((tensorGradient_inner he i j hp).symm.mul (ae_eq_refl φ)))

theorem SobolevSlab.tensor_joint (hs : SobolevSlab r
    (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (he : Orthonormal ℝ e) (hc : 0 < c) (N : ℕ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient (tensorFlow N r) (tensorGradient N e r) e s :=
  CanonicalPartials.tensor_joint hs.canonical_partials he hc N

theorem SobolevSlab.tensor_distribution (hs : SobolevSlab r
    (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (he : Orthonormal ℝ e) (hc : 0 < c) (N : ℕ) :
    DistributionGradient (tensorFlow N r) (tensorGradient N e r) e t :=
  distributionGradient_of_joint (hs.tensor_joint he hc N)

end JabinWang
