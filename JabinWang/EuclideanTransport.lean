import JabinWang.EuclideanTorus
import JabinWang.TransportRate

/-!
# Remark 5 for Euclidean geodesic distance

The unnormalized Euclidean product distance contributes a factor of
sqrt(k d) to the estimates for k points on a d-dimensional torus.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N k d : ℕ} {p : ℝ} {r : Cell d → ℝ}

theorem torusReferenceLaw_probability (hr : ∀ x, 0 ≤ r x)
    (hn : ∫ x, r x ∂torusVolume d = 1) : IsProbabilityMeasure (torusReferenceLaw r) := by
  haveI := lawOfDensity_probability (ae_of_all _ hr) hn
  exact Measure.isProbabilityMeasure_map continuous_torusPoint.measurable.aemeasurable

theorem remark5_euclidean {f : (Fin k → Cell d) → ℝ} (hp : 0 < p) (hk : 0 < k)
    (hf : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ f x)
    (hm : (∫ x, f x ∂Measure.pi fun _ => torusVolume d) = 1) (hMf : Measurable f)
    (hr : ∀ x, 0 < r x) (hMr : Measurable r) (hn : ∫ x, r x ∂torusVolume d = 1) :
    wasserstein p ((torusLaw f).map toEuclideanTorus)
        ((Measure.pi fun _ : Fin k => torusReferenceLaw r).map toEuclideanTorus) ≤
      ENNReal.ofReal (Real.sqrt (k * (d : ℝ)) / 2) *
        (k * particleKL (torusVolume d) f r / 2) ^ (1 / (2 * p)) := by
  haveI := torusLaw_probability hf hm
  haveI := torusReferenceLaw_probability (fun x => (hr x).le) hn
  refine (wasserstein_euclidean_le hp).trans ((mul_le_mul_of_nonneg_left
    (remark5 hp hk hf hm hMf hr hMr hn) (zero_le _)).trans_eq ?_)
  rw [← mul_assoc, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp [div_eq_mul_inv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t s σ c C : ℝ} {τ : ℕ → ℝ}

/-- Apply either of the two rate theorems to any ordered selection. -/
theorem SelectedFamily.euclidean_rate {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : SelectedFamily ρ q r v e F f κ t σ c τ Regular)
    (hu : TransportRate ρ q r v t C) (hp : 0 < p) (hn : 0 < N) (hk : 0 < k)
    (a : Fin k ↪ Fin N) (hs : s ∈ Icc 0 t) :
    wasserstein p (((torusLaw (q N s)).map (fun x => x ∘ a)).map toEuclideanTorus)
        ((Measure.pi fun _ : Fin k => torusReferenceLaw (v s)).map toEuclideanTorus) ≤
      ENNReal.ofReal (Real.sqrt (k * (d : ℝ)) / 2) *
        ENNReal.ofReal (k * C / (2 * N)) ^ (1 / (2 * p)) := by
  obtain ⟨_, _, ho⟩ := (h.law N hn).equation
  haveI := torusLaw_probability (ae_of_all _ (ho.nonneg s)) (ho.mass s hs)
  haveI := torusReferenceLaw_probability (fun x => (h.pos hs x).le) (h.density s hs).2
  have ha : Measurable (fun x : Fin N → FlatTorus d => x ∘ a) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (a i)
  haveI := Measure.isProbabilityMeasure_map (μ := torusLaw (q N s)) ha.aemeasurable
  have hh : marginalTransport p k (q N s) (v s) ≤ intervalTransport p k (q N) v t :=
    le_iSup₂_of_le s hs le_rfl
  have hb := (wasserstein_le_marginalTransport a).trans (hh.trans ((hu p hp).1 N hn k hk).2)
  refine (wasserstein_euclidean_le hp).trans ((mul_le_mul_of_nonneg_left hb (zero_le _)).trans_eq ?_)
  rw [← mul_assoc, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp [div_eq_mul_inv]

end JabinWang
