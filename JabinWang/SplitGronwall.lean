import JabinWang.SplitBalance
import JabinWang.AlmostEverywhereTime

/-!
# Endpoint comparison retaining the dissipation in equation (41)
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder
variable {R A G J K : ℝ}

/-- The viscosity error up to the comparison time is bounded by
its value there. This only uses positive intermediate times. -/
theorem lemma2Coefficient_mono (N : ℕ) (S : ℝ) (κ : KernelDistribution d)
    (f : Cell d → ℝ) (M : ℝ) (hβ : 0 < β) {t : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    lemma2Coefficient N S κ f β M t * t ≤ lemma2Coefficient N S κ f β M s * s := by
  rw [lemma2Coefficient_mul ht,lemma2Coefficient_mul (ht.trans_le hs)]
  have hd : 0 ≤ divergenceSize f := ENNReal.toReal_nonneg
  unfold fisherBudget
  gcongr

/-- The given densities occur in the integral, so Gronwall only uses
an almost-everywhere comparison in the interior of the prefix.
Its continuous majorant also controls the selected endpoint. -/
theorem SplitBalance.gronwall (h : SplitBalance ρ q w e r v κ f σ τ β T M J)
    (hβ : 0 < β) (hJ : 0 ≤ J)
    (hq : ParticleVersion ρ q T) (hv : ReferenceVersion r v T c)
    (hd : EntropyDefect (entropyDefect q w f κ τ) T) (hs : s ∈ Icc 0 T) :
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N +
      β / 2 * fisherIntegral ρ w e r s + 1 / N ≤
      Real.exp (J * s) * (particleEntropy (torusVolume d) (ρ 0) (r 0) + 1 / N +
        lemma2Coefficient N (initialBoltzmann ρ) κ f β M s * s * |σ-τ|) := by
  let P (t : ℝ) := particleEntropy (torusVolume d) (ρ t) (r t) + 1 / N
  have ha : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hb : uIcc 0 s ⊆ uIcc 0 T := by
    rwa [uIcc_of_le hs.1,uIcc_of_le (hs.1.trans hs.2)]
  have hi : IntervalIntegrable P volume 0 s :=
    (h.integrable.mono_set hb).add intervalIntegrable_const
  refine le_trans ?_ (integral_gronwall_majorant_ae hs.1 hJ hi ?_)
  · unfold P
    linarith only [h.bound s hs]
  have ht : ∀ᵐ t ∂volume.restrict (Icc 0 s), t ∈ Ioc (0 : ℝ) s := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [ht,ae_restrict_of_ae_restrict_of_subset ha hq.agree,
    ae_restrict_of_ae_restrict_of_subset ha hv.agree] with t hu hq' hv'
  have hx := ha (Ioc_subset_Icc_self hu)
  have hL := h.bound t hx
  rw [← particleEntropy_congr_law _ hq',particleEntropy_congr_reference _ hv'] at hL
  have he := mul_le_mul_of_nonneg_right
    (lemma2Coefficient_mono N (initialBoltzmann ρ) κ f M hβ hu.1 hu.2) (abs_nonneg (σ-τ))
  have hF := mul_nonneg (div_nonneg hβ.le zero_le_two) (fisherIntegral_nonneg ρ w e r t)
  have hD := div_nonneg (hd.nonneg t hx) (Nat.cast_nonneg (α := ℝ) N)
  unfold P
  linarith only [hL,he,hF,hD]
end JabinWang
