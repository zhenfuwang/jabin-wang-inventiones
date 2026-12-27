import JabinWang.ComparisonEnvelope
import JabinWang.SingularTrace
import JabinWang.InviscidSlopeSlice
import JabinWang.PowerDivergence

/-!
# Intrinsic first-order size without second derivatives
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open SingularFlow

open FirstOrder

variable {T : ℝ}

/-- The maximum component norm is attained as an essential bound as
soon as it has any finite upper bound. -/
theorem attained (h : ∃ L, 0 ≤ L ∧ FirstOrderBound r P t L) :
    FirstOrderBound r P t (firstOrderSize r P t) := by
  let S := {L | 0 ≤ L ∧ FirstOrderBound r P t L}
  obtain ⟨u, _, hu, hm⟩ := exists_seq_tendsto_sInf (S := S) h ⟨0, fun _ hx => hx.1⟩
  have hb (n : ℕ) : FirstOrderBound r P t (u n) := (hm n).2
  filter_upwards [ae_all_iff.mpr hb] with s hs
  filter_upwards [ae_all_iff.mpr hs] with x hx
  exact ⟨ge_of_tendsto' hu fun n => (hx n).1, fun j => ge_of_tendsto' hu fun n => (hx n).2 j⟩

theorem intrinsic (hr : W1Reference r T c B C) :
    FirstOrderBound r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) T
      (FirstOrder.size r T) := by
  refine attained ⟨max B C, hr.density_nonneg.trans (le_max_left _ _), ?_⟩
  filter_upwards [hr.spatial] with s hs
  obtain ⟨g, hg, hb⟩ := hs.gradient
  have he (j) : canonicalGrad r s j =ᵐ[torusVolume d] g j :=
    ae_restrict_of_ae (canonical_gradient hg j)
  filter_upwards [hs.bounded, ae_all_iff.mpr he, ae_all_iff.mpr hb] with x hx hu hv
  refine ⟨hx.trans (le_max_left _ _), fun j => ?_⟩
  exact (congrArg abs (hu j)).trans_le ((hv j).trans (le_max_right _ _))

theorem selected_bound (hr : W1Reference r T c B C)
    (hp : SelectedDensity r p T c B G) (hG : 0 ≤ G) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ j,
      ∀ᵐ x ∂volume, |spatialGradient p s j x| ≤ FirstOrder.size r T := by
  filter_upwards [intrinsic hr, gradient_eq hp hG] with s hs he
  intro j
  refine periodic_ae_bound (((hp.regular hG).slices s).periodic_grad j) ?_
  filter_upwards [hs, ae_restrict_of_ae (he j)] with x hx he'
  exact (congrArg abs he').trans_le (hx.2 j)

/-- Reflection preserves the essential component bound. The tails
are fixed at a good interior time, so the extension does not use any
bound on the initial or terminal weak derivatives. -/
theorem extend (hr : W1Reference r T c B C)
    (hp : SelectedDensity r p T c B G) (hG : 0 ≤ G) (hT : 0 < T) :
    ∃ v, SelectedDensity r v T c B G ∧ Envelope (spatialGradient v) (FirstOrder.size r T) := by
  have hh := selected_bound hr hp hG
  obtain ⟨a, ha, hat⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hh)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hT)
  have hb := ae_reflectedTime hat (ha (Ioo_subset_Icc_self hat)) hh
  have hv := hp.reflect hat
  refine ⟨_, hv, fun j => ?_⟩
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (((hv.regular hG).measurable j).norm) measurable_const)).mpr (hb.mono fun _ hs => hs j)

end RoughReference

end JabinWang
