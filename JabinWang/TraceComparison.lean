import JabinWang.ClusterKL
import JabinWang.Simultaneous

/-!
# Comparing one joint law with several references

Neither the original entropy estimate nor its quadratic refinement
depends on which reference was used to obtain the particle traces.
The essential suprema also transfer without a common exceptional
set indexed by all possible references.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {ρ q q' : ℝ → (Fin N → Cell d) → ℝ}
  {r v v' z : ℝ → Cell d → ℝ} {B : ℝ → ℝ}
  {t c σ σN : ℝ} {κ : KernelDistribution d} {f : Cell d → ℝ}

private theorem continuous_entropy_majorant (A : ℝ) (H : ℝ≥0∞)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun u => ENNReal.ofReal (Real.exp (A * u)) * (H + ENNReal.ofReal (g u))) :=
  (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id).rexp).ennreal_mul
    (continuous_const.add (ENNReal.continuous_ofReal.comp hg))
    (fun _ => Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    (fun _ => Or.inr ENNReal.ofReal_ne_top)

theorem FirstOrder.extendedUpper_continuous :
    Continuous (extendedUpper ρ r κ f t σ σN c) := by
  unfold extendedUpper
  exact continuous_entropy_majorant _ _ (g := fun s =>
    coefficient ρ r f t σ σN c * (1 + s * (1 + kernelNorm κ ^ 2)) * |σ - σN|) (by fun_prop)

namespace ClosedTraces

variable (h : ClosedTraces ρ q z t B) (hn : 0 < N) (hρ : ProbabilityData ρ t)
    (hv : ReferenceVersion r v t c)
include h hn hρ hv

theorem compare_original (ha : ∀ᵐ u ∂volume.restrict (Icc 0 t),
    particleKL (torusVolume d) (ρ u) (r u) ≤ FirstOrder.extendedUpper ρ r κ f t σ σN c u) :
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s :=
  fun s hs => (h.essential hs).kl_le hn hs hρ hv h.measurable.of_uncurry_left
    (h.nonneg s) (h.mass s hs) FirstOrder.extendedUpper_continuous.continuousWithinAt ha

theorem compare_quadratic (hp : ParticleVersion ρ q' t) (hu : ReferenceVersion r v' t c)
    (ha : QuadraticEstimate ρ q' r v' κ t σ σN c) :
    QuadraticEstimate ρ q r v κ t σ σN c := by
  unfold QuadraticEstimate
  intro G L H₀ θ hθ hle s hs
  have hδ : (1 / N : ℝ≥0∞) ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr hn.ne')
  exact (h.essential hs).kl_add_le hn hs hρ hv h.measurable.of_uncurry_left
    (h.nonneg s) (h.mass s hs) hδ (continuous_entropy_majorant _ _
      (g := fun u => viscosityRate σ σN L * u) (by fun_prop)).continuousWithinAt
    (ha.inequality hu hp hθ hle)

theorem compare_suprema :
    intervalKL q v t = essentialKL ρ r t ∧
    ∀ k, intervalMarginalError k q v t = essentialMarginalError k ρ r t := by
  refine ⟨le_antisymm (iSup₂_le fun s hs => ?_)
    (essentialKL_le_intervalKL hv (h.version hρ.measurable)), ?_⟩
  · exact (h.essential hs).kl_le hn hs hρ hv h.measurable.of_uncurry_left
      (h.nonneg s) (h.mass s hs) (B := fun _ => essentialKL ρ r t)
      continuousWithinAt_const (ENNReal.ae_le_essSup _)
  · intro k
    refine le_antisymm (iSup₂_le fun s hs => (h.essential hs).marginal_le hs hρ hv
      h.measurable.of_uncurry_left (h.mass s hs) k) ?_
    apply essSup_le_of_ae_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, h.agree, hv.agree] with s hs he he'
    have hr : v s =ᵐ[torusVolume d] r s := ae_restrict_of_ae he'
    exact (marginalError_congr k he hr).ge.trans (le_iSup₂_of_le s hs le_rfl)

end ClosedTraces
end JabinWang
