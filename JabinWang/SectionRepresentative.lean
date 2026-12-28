import JabinWang.SectionFisher
import JabinWang.RemainderBound
import JabinWang.InviscidPeriodicLipschitz
import JabinWang.InviscidLogGradient
import JabinWang.OriginalInteraction
import JabinWang.Theorem1Sobolev

/-!
# A regular slice from a weak gradient bound and invariance under null changes
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}

theorem GradientSize.congr {f : Fin d → Cell d → ℝ} (h : GradientSize g M)
    (hf : ∀ j, f j =ᵐ[volume] g j) : GradientSize f M := by
  refine ⟨h.nonneg,?_⟩
  filter_upwards [h.bound,ae_restrict_of_ae (ae_all_iff.mpr hf)] with x hx he
  simpa only [he] using hx

/-- For Lemma 4 there is no need to prescribe a pointwise upper bound
on the reference density. A bounded weak gradient supplies one. -/
theorem GradientSize.representative (hm : GradientSize g M) (hr : TorusW11 r g)
    (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ r x) (hp : (∫ x, r x ∂torusVolume d) = 1) :
    ∃ v f G, v =ᵐ[volume] r ∧ (∀ j, f j =ᵐ[volume] g j) ∧ RelativeFlow.State v f c G := by
  have hb (j) : ∀ᵐ x ∂volume, ‖g j x‖ ≤ M := by
    apply periodic_ae_bound (hr.periodic_grad j)
    filter_upwards [hm.bound] with x hx
    exact abs_le_of_sq_le_sq ((single_le_sum (f := fun k => g k x ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)).trans hx) hm.nonneg
  obtain ⟨v,hv,hL⟩ := exists_lipschitz_of_weak_bound hm.nonneg hr.locally_integrable
    hr.cover_partial hb
  let D : NNReal := ⟨d * M,mul_nonneg (Nat.cast_nonneg d) hm.nonneg⟩
  have hd : LipschitzWith D v := LipschitzWith.of_dist_le_mul hL
  have hc' := hd.continuous
  have hper (b : Fin d → ℤ) : Function.Periodic v (fun l => (b l : ℝ)) := by
    let y : Cell d := fun l => (b l : ℝ)
    have e : (fun x => v (x + y)) = v := by
      refine Measure.eq_of_ae_eq (μ := volume) ?_
        (hc'.comp (continuous_id.add continuous_const)) hc'
      filter_upwards [(measurePreserving_add_right volume y).quasiMeasurePreserving.ae hv,hv]
        with x hx hy
      exact hx.trans ((hr.periodic b x).trans hy.symm)
    exact congrFun e
  have hlow : (fun x => max c (v x)) = v := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ (continuous_const.max hc') hc'
    filter_upwards [hv,periodic_ae_of_cell (p := fun a => c ≤ a) hr.periodic hl] with x hx hy
    exact max_eq_right (hy.trans_eq hx.symm)
  obtain ⟨R,hR⟩ := Inviscid.periodic_bound hc' hper
  let f := fun j => cellPartial j v
  have hf (j) : Measurable (f j) := measurable_fderiv_apply_const ℝ v (Pi.single j 1)
  have ht (j) : LocallyIntegrable (f j) volume :=
    (locallyIntegrable_const (D : ℝ)).mono (hf j).aestronglyMeasurable
      (ae_of_all _ fun x => (lipschitz_partial_bound hd j x).trans (le_abs_self _))
  have he (j) : f j =ᵐ[volume] g j :=
    (lipschitz_weak_partial hd j).unique_ae ((hr.cover_partial j).congr hv (ae_eq_refl _))
      hc'.locallyIntegrable (ht j) (hr.local_grad j)
  have hw := hr.congr_ae hv.symm hper (fun j => (he j).symm) (cellPartial_periodic hper)
  refine ⟨v,f,max R (D : ℝ),hv,he,⟨⟨hw,hc',fun x => max_eq_right_iff.mp (congrFun hlow x),hf,
    fun j x => (lipschitz_partial_bound hd j x).trans (le_max_right _ _)⟩,
    hc,fun x => (hR x).trans (le_max_left _ _),?_⟩⟩
  exact (integral_congr_ae (ae_restrict_of_ae hv)).trans hp

theorem sliceFisher_congr {f : Fin d → Cell d → ℝ} {v : Cell d → ℝ}
    (hv : v =ᵐ[volume] r) (hf : ∀ j, f j =ᵐ[volume] g j) :
    sliceFisher ρ u e v f s = sliceFisher ρ u e r g s := by
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun i _ => integral_congr_ae ?_)
  filter_upwards [particleSlice_spatial_ae ρ s i hv,
    particleSlice_spatial_ae ρ s i (ae_all_iff.mpr hf)] with z hz hh
  simp only [sliceResidual,RelativeFlow.score,hz,hh]
end JabinWang
