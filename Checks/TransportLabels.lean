import Checks.TerminalLabels
import JabinWang.TorusLawEquality
import JabinWang.TransportRate

/-!
# Transport detects the biased terminal label

The original densities are normalized at every time. Assigning a single
particle the strip law at the terminal time leaves the essential error
zero but gives a strictly positive transport error there, independently
of N. A common selection recovers zero error for all orders and exponents.
-/

namespace JabinWang.Checks.TerminalLabels
open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable def transportDefect (p : ℝ) : ℝ≥0∞ :=
  wasserstein p (torusLaw (productDensity 1 strip))
    (torusLaw (productDensity 1 (fun _ : Cell 2 => 1)))

variable {N : ℕ} {p t : ℝ}

theorem transportDefect_pos (hp : 0 < p) : 0 < transportDefect p := by
  refine pos_of_ne_zero fun hz => defect_pos.ne' ?_
  have he := (wasserstein_torusLaw_eq_zero_iff hp (measurable_productDensity 1 strip_measurable)
    (measurable_productDensity 1 measurable_const)
    (ae_of_all _ (productDensity_nonneg 1 strip_nonneg))
    (ae_of_all _ (productDensity_nonneg 1 fun _ => zero_le_one))
    (integral_productDensity 1 strip_mass) (integral_productDensity 1 (by simp))).mp hz
  unfold defect
  rw [eLpNorm_congr_ae (he.sub (ae_eq_refl _)), sub_self, eLpNorm_zero]

theorem transportDefect_le (ht : 0 < t) (hn : 0 < N) (p : ℝ) :
    transportDefect p ≤ intervalTransport p 1 (flow t N) (fun _ _ => 1) t := by
  let i : Fin N := ⟨0, hn⟩
  refine le_trans ?_ (le_iSup₂_of_le t (right_mem_Icc.mpr ht.le) le_rfl)
  refine le_trans ?_ (wasserstein_le_marginalTransport (singleLabel i))
  have he : flow t N t = biasedParticle i := by ext; simp [flow, hn, i]
  have hb : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume 2), 0 ≤ biasedParticle i x :=
    ae_of_all _ fun _ => strip_nonneg _
  rw [he, ← torusLaw_marginal _ hb (biasedParticle_mass i), biasedParticle_marginal,
    ← torusLaw_product 1 (fun _ => zero_le_one) measurable_const (by simp)]
  exact le_rfl

theorem transport_counterexample (ht : 0 < t) :
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let F := shearField singularProfile
    (∀ p : ℝ, 0 < p → ¬ Tendsto (fun N => intervalTransport p 1 (flow t N) r t) atTop (𝓝 0)) ∧
    ∃ v q, SelectedFamily (flow t) q r v shearBasis F 0 lineKernel t 1 1 (fun _ => 1) ∧
      ∀ N, 0 < N → ∀ p : ℝ, 0 < p → ∀ k, 0 < k →
        intervalTransport p k (q N) v t = 0 ∧ essentialTransport p k (flow t N) r t = 0 := by
  intro r F
  obtain ⟨hsol, _, v, q, h, he⟩ := counterexample ht
  refine ⟨fun p hp hlim => (transportDefect_pos hp).not_ge (ge_of_tendsto hlim ?_),
    v, q, h, fun N hn p hp k hk => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with N hn using transportDefect_le ht hn p
  have hfin := (hsol N hn).2.2.trans_ne ENNReal.zero_ne_top
  rw [← (h.law N hn).transport_eq h.toReferenceVersion hfin hp k, and_self]
  have hu := (h.law N hn).intervalTransport_le h.toReferenceVersion hp k
  rw [(he N hn).2.2 k hk, transportBound_zero hp] at hu
  exact le_antisymm hu (zero_le _)

end JabinWang.Checks.TerminalLabels
