import JabinWang.DelortJoint
import JabinWang.StrongChaos

/-!
# Agreement of the two joint pairings

Exchangeability of the density on almost every slice gives invariance
of the spacetime law under each transposition. For an absolutely
integrable ordinary product the two halves of the Delort pairing
therefore have equal integrals.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {K : Fin d → Cell d → ℝ} {A t : ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {φ : ℝ × (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

theorem swap_preserves (hp : ProbabilityData ρ t) (hx : ExchangeableOn ρ t) (i l : Fin N) :
    let μ := particleLaw (jointVolume N d) ρ t
    MeasurePreserving (swapped i l) μ μ := by
  let m := volume.restrict (Ioc (0 : ℝ) t)
  let ν := m.prod (jointVolume N d)
  let w := fun z : ℝ × (Fin N → Cell d) => ENNReal.ofReal (ρ z.1 z.2)
  have hw : Measurable w := hp.measurable.ennreal_ofReal
  have hs : MeasurePreserving (swapped i l) ν ν :=
    (MeasurePreserving.id m).prod
      (measurePreserving_piCongrLeft (fun _ : Fin N => torusVolume d) (Equiv.swap i l)).symm
  have hr : Function.uncurry ρ ∘ swapped i l =ᵐ[ν] Function.uncurry ρ := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hp.measurable.comp hs.measurable) hp.measurable)).mpr
    unfold m
    rw [restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hx] with s hs'
    filter_upwards [hs' (Equiv.swap i l)] with x he'
    exact he'
  have he : w ∘ swapped i l =ᵐ[ν] w := hr.mono fun _ he => congrArg ENNReal.ofReal he
  refine ⟨hs.measurable, ?_⟩
  change (ν.withDensity w).map (swapped i l) = ν.withDensity w
  ext S hS
  rw [Measure.map_apply hs.measurable hS, withDensity_apply _ (hs.measurable hS),
    withDensity_apply _ hS]
  have hi := setLIntegral_map (μ := ν) hS hw hs.measurable
  rw [hs.map_eq] at hi
  exact (lintegral_congr_ae (ae_restrict_of_ae he.symm)).trans hi.symm

noncomputable def ordinaryPair (K : Fin d → Cell d → ℝ)
    (φ : ℝ × (Fin N → Cell d) → ℝ) (i l : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) :=
  particlePartial φ i j z * K j (z.2 i - z.2 l)

theorem OddVelocity.average (h : OddVelocity K A) (φ : ℝ × (Fin N → Cell d) → ℝ)
    (i l j) (z : ℝ × (Fin N → Cell d)) :
    delortPair K φ i l j z =
      (ordinaryPair K φ i l j z + ordinaryPair K φ i l j (swapped i l z)) / 2 := by
  have he : K j (z.2 l - z.2 i) = -K j (z.2 i - z.2 l) := by rw [← neg_sub, h.odd]
  simp only [delortPair, ordinaryPair, swapped, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, he]
  ring

theorem OddVelocity.integral_pair (h : OddVelocity K A) {i l : Fin N} {j : Fin d}
    (hs : MeasurePreserving (swapped i l) μ μ) (hi : Integrable (ordinaryPair K φ i l j) μ) :
    Integrable (delortPair K φ i l j) μ ∧
      (∫ z, delortPair K φ i l j z ∂μ) = ∫ z, ordinaryPair K φ i l j z ∂μ := by
  let W := ordinaryPair K φ i l j
  have hv : Integrable (fun z => W (swapped i l z)) μ := hs.integrable_comp_of_integrable hi
  have ht : (∫ z, W (swapped i l z) ∂μ) = ∫ z, W z ∂μ := by
    have hu : Integrable W (μ.map (swapped i l)) := by rw [hs.map_eq]; exact hi
    rw [← integral_map hs.measurable.aemeasurable hu.aestronglyMeasurable, hs.map_eq]
  have he : delortPair K φ i l j = fun z => (W z + W (swapped i l z)) / 2 :=
    funext (h.average φ i l j)
  change Integrable W μ at hi
  rw [he]
  refine ⟨(hi.add hv).div_const _, ?_⟩
  rw [integral_div, integral_add hi hv, ht]
  change ((∫ z, W z ∂μ) + ∫ z, W z ∂μ) / 2 = ∫ z, W z ∂μ
  ring

private theorem split_pairs {V : Fin N → Fin N → Fin d → ℝ × (Fin N → Cell d) → ℝ}
    (hi : ∀ i l j, Integrable (V i l j) μ) :
    (∫ z, (∑ i, ∑ l, ∑ j, V i l j z) / N ∂μ) =
      (∑ i, ∑ l, ∑ j, ∫ z, V i l j z ∂μ) / N := by
  have hl (i l) (_ : l ∈ Finset.univ) := integrable_finset_sum univ fun j _ => hi i l j
  have hj (i) (_ : i ∈ Finset.univ) := integrable_finset_sum univ (hl i)
  rw [integral_div, integral_finset_sum univ hj]
  simp_rw [integral_finset_sum univ (hl _), integral_finset_sum univ (fun j _ => hi _ _ j)]

theorem OddVelocity.integral_drift (h : OddVelocity K A)
    (hs : ∀ i l : Fin N, MeasurePreserving (swapped i l) μ μ)
    (hi : ∀ i l j, Integrable (ordinaryPair K φ i l j) μ) :
    (∫ z, delortDrift K φ z ∂μ) = ∫ z, jointDrift K φ z ∂μ := by
  have he (i l j) := h.integral_pair (hs i l) (hi i l j)
  have hj : jointDrift K φ = fun z => (∑ i, ∑ l, ∑ j, ordinaryPair K φ i l j z) / N :=
    funext (jointDrift_full h.zero φ)
  rw [hj, split_pairs hi]
  unfold delortDrift
  rw [split_pairs (fun i l j => (he i l j).1)]
  simp_rw [fun i l j => (he i l j).2]

end JabinWang.Inviscid
