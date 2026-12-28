import JabinWang.TraceMarginal
import JabinWang.ParticleVersion

/-!
# Entropy and marginal errors are independent of density versions
-/

namespace JabinWang

open MeasureTheory Set

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {T t : ℝ}

theorem ParticleVersion.essential_error (h : ParticleVersion ρ q T) (ht : t ≤ T)
    (r : ℝ → Cell d → ℝ) (k : ℕ) :
    essentialMarginalError k ρ r t = essentialMarginalError k q r t := by
  apply essSup_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht) h.agree]
    with s hs
  exact marginalError_congr k hs (ae_eq_refl _)

theorem ParticleVersion.essential_kl (h : ParticleVersion ρ q T) (ht : t ≤ T)
    (r : ℝ → Cell d → ℝ) : essentialKL ρ r t = essentialKL q r t := by
  apply essSup_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht) h.agree]
    with s hs
  exact particleKL_congr hs (ae_eq_refl _)

theorem interval_error_congr (h : ∀ s ∈ Icc 0 T, ρ s =ᵐ[Measure.pi fun _ => torusVolume d] q s)
    (r : ℝ → Cell d → ℝ) (k : ℕ) :
    intervalMarginalError k ρ r T = intervalMarginalError k q r T :=
  iSup_congr fun s => iSup_congr fun hs => marginalError_congr k (h s hs) (ae_eq_refl _)

end JabinWang
