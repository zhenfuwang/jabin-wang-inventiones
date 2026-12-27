import JabinWang.InviscidLaw
import JabinWang.ParticleKL

/-!
# The empirical logarithmic observable for Theorem 2

The observation is a sum over all particles. Its integrability and
the splitting of the entropy only use boundedness of the logarithm.
No time regularity or particle gradient occurs here.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset Real
open scoped ENNReal

noncomputable abbrev jointVolume (N d : ℕ) : Measure (Fin N → Cell d) :=
  Measure.pi fun _ => torusVolume d

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {p : (Fin N → Cell d) → ℝ} {B t s : ℝ}

noncomputable def observation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (φ : ℝ → Cell d → ℝ) (s : ℝ) : ℝ :=
  ∫ x, ρ s x * (∑ i, φ s (x i)) ∂jointVolume N d

noncomputable def logarithm (r : ℝ → Cell d → ℝ) (s : ℝ) (x : Cell d) := log (r s x)

structure LogPath (r : ℝ → Cell d → ℝ) (t B : ℝ) : Prop where
  measurable : Measurable (Function.uncurry r)
  pos : ∀ s ∈ Icc 0 t, ∀ x, 0 < r s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, r s x ∂torusVolume d) = 1
  bound : ∀ s ∈ Icc 0 t, ∀ x, |log (r s x)| ≤ B

namespace LogPath

theorem endpoint (h : LogPath r t B) (hs : s ∈ Icc 0 t)
    (hp : ∀ᵐ x ∂jointVolume N d, 0 ≤ p x) (hm : (∫ x, p x ∂jointVolume N d) = 1)
    (hf : absoluteKL (jointVolume N d) p ≠ ∞) :
    EntropyEndpoint (jointVolume N d) p (productDensity N (r s)) := by
  have hpos (x : Fin N → Cell d) : 0 < productDensity N (r s) x :=
    prod_pos fun i _ => h.pos s hs (x i)
  refine ⟨hp, ae_of_all _ fun x => (hpos x).le, ae_of_all _ fun x he => ((hpos x).ne' he).elim,
    (absoluteKL_formula hp hm).1.mp hf, (integrable_of_integral_eq_one hm).mul_of_top_left ?_⟩
  refine memLp_top_of_bound
    (measurable_productDensity N (h.measurable.of_uncurry_left (x := s))).log.aestronglyMeasurable
    (N * B) (ae_of_all _ fun x => ?_)
  rw [log_productDensity (fun i => h.pos s hs (x i))]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h.bound s hs (x i)).trans_eq (by simp))

theorem split (h : LogPath r t B) (hs : s ∈ Icc 0 t)
    (he : EntropyEndpoint (jointVolume N d) (ρ s) (productDensity N (r s))) :
    particleEntropy (torusVolume d) (ρ s) (r s) =
      (logPairing (jointVolume N d) (ρ s) (ρ s) - observation ρ (logarithm r) s) / N := by
  rw [particleEntropy, normalizedRelativeEntropy_split he]
  have hu (x : Fin N → Cell d) : log (productDensity N (r s) x) = ∑ i, logarithm r s (x i) :=
    log_productDensity (fun i => h.pos s hs (x i))
  simp only [observation, logPairing, hu, jointVolume]

theorem observation_bound (h : LogPath r t B) (hs : s ∈ Icc 0 t)
    (hp : ∀ᵐ x ∂jointVolume N d, 0 ≤ ρ s x) (hm : (∫ x, ρ s x ∂jointVolume N d) = 1) :
    |observation ρ (logarithm r) s| ≤ N * B := by
  rw [observation, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_of_integral_eq_one hm).mul_const
    (N * B)) ?_).trans_eq ?_
  · filter_upwards [hp] with x hx
    rw [norm_mul, Real.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((sum_le_sum fun i _ => h.bound s hs (x i)).trans_eq (by simp))) hx
  · rw [integral_mul_const, hm, one_mul]

theorem observation_measurable (h : LogPath r t B) (hm : Measurable (Function.uncurry ρ)) :
    StronglyMeasurable (observation ρ (logarithm r)) := by
  have hl : Measurable (fun z : ℝ × (Fin N → Cell d) => ∑ i, logarithm r z.1 (z.2 i)) :=
    Finset.measurable_sum _ fun i _ => h.measurable.log.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact (hm.mul hl).stronglyMeasurable.integral_prod_right'

end LogPath
end JabinWang.Inviscid
