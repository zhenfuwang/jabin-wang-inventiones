import JabinWang.Entropy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform control of bounded test pairings

Above a density threshold the entropy controls the error. Below it, the
unweighted L¹ norm of the test controls the error. This gives both uniform
absolute continuity and the extension of pairing limits to bounded tests.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Split at a fixed density level. The correction terms in the entropy
make the cost nonnegative and cancel after integration against a probability
measure when the density has mass one. -/
private theorem entropy_split {x y C η : ℝ} (hx : 0 ≤ x) (hy : |y| ≤ C) (hη : 0 < η) :
    ‖x * y‖ ≤ (x * Real.log x - x + 1) * η + |y| * Real.exp (1 + C / η) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
  rcases le_or_gt x (Real.exp (1 + C / η)) with h | h
  · have h₀ : 0 ≤ x * Real.log x - x + 1 := by
      have ht := mul_le_entropy_exp hx 0 zero_lt_one
      rw [Real.log_one, Real.exp_zero, div_one] at ht
      linarith
    rw [mul_comm x |y|]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg h₀ hη.le))
  · have hlog := Real.log_lt_log (Real.exp_pos _) h
    rw [Real.log_exp] at hlog
    have hC : C ≤ (Real.log x - 1) * η :=
      (div_le_iff₀ hη).mp (by linarith only [hlog])
    refine (mul_le_mul_of_nonneg_left (hy.trans hC) hx).trans ?_
    linarith only [hη, mul_nonneg (abs_nonneg y) (Real.exp_pos (1 + C / η)).le]

variable {Ω ι : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
  {l : Filter ι} {p : ι → Ω → ℝ} {B : ℝ}
  (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ᶠ i in l, (∫ x, p i x ∂m) = 1)
  (he : ∀ᶠ i in l, Integrable (fun x => p i x * Real.log (p i x)) m ∧
    (∫ x, p i x * Real.log (p i x) ∂m) ≤ B)

include hp hm he

/-- A small unweighted L¹ norm suffices uniformly over tests with a fixed
supremum bound. -/
private theorem small_pairing (C ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : Ω → ℝ, Measurable φ → (∀ x, |φ x| ≤ C) →
      (∫ x, |φ x| ∂m) < δ → ∀ᶠ i in l, |∫ x, p i x * φ x ∂m| < ε := by
  obtain ⟨η, hη, hsmall⟩ := exists_pos_mul_lt hε B
  let M := Real.exp (1 + C / η)
  have hM : 0 < M := Real.exp_pos _
  refine ⟨(ε - B * η) / M, div_pos (sub_pos.mpr hsmall) hM, ?_⟩
  intro φ hφ hb hδ
  have hi : Integrable φ m := (integrable_const C).mono' hφ.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  filter_upwards [hm, he] with i hmass h
  have hi' := integrable_of_integral_eq_one hmass
  have h₁ : Integrable (fun x => p i x * Real.log (p i x) - p i x + 1) m :=
    (h.1.sub hi').add (integrable_const _)
  have hu : m.real univ = 1 := by
    change (m univ).toReal = 1
    rw [measure_univ, ENNReal.toReal_one]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h₁.mul_const η).add (hi.abs.mul_const M))
    (ae_of_all _ fun x => entropy_split (hp i x) (hb x) hη)).trans_lt ?_
  simp only [Pi.add_apply]
  rw [integral_add (h₁.mul_const η) (hi.abs.mul_const M), integral_mul_const,
    integral_mul_const, integral_add (h.1.sub' hi') (integrable_const _),
    integral_sub h.1 hi', integral_const, hu, one_smul, hmass, sub_add_cancel]
  linarith only [mul_le_mul_of_nonneg_right h.2 hη.le, (lt_div_iff₀ hM).mp hδ]

/-- A common entropy bound prevents concentration on small sets. -/
theorem entropy_uniform_ac :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set Ω, MeasurableSet S → m.real S < δ →
      ∀ᶠ i in l, (∫ x in S, p i x ∂m) ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := small_pairing hp hm he 1 ε hε
  refine ⟨δ, hδ, fun S hS hμ => ?_⟩
  let φ := S.indicator (fun _ => (1 : ℝ))
  have hφ (x) : |φ x| = φ x := abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)
  have hb (x) : |φ x| ≤ 1 := by
    rw [hφ]
    by_cases hx : x ∈ S <;> simp [φ, hx]
  have hi : (∫ x, |φ x| ∂m) < δ := by
    simp_rw [hφ]
    simpa only [φ, integral_indicator_const _ hS, smul_eq_mul, mul_one] using hμ
  filter_upwards [hs φ (measurable_const.indicator hS) hb hi] with i h
  have heq : (fun x => p i x * φ x) = S.indicator (p i) := by
    funext x
    by_cases hx : x ∈ S <;> simp [φ, hx]
  rw [heq, integral_indicator hS] at h
  exact (le_abs_self _).trans h.le

/-- Pairing limits pass from a uniformly bounded approximating sequence
to its almost-everywhere limit, without first choosing a limiting density. -/
theorem exists_pairing_limit {φ : Ω → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ x, |φ x| ≤ C)
    {ψ : ℕ → Ω → ℝ} (hψ : ∀ n, Measurable (ψ n)) (hC : ∃ C, ∀ n x, |ψ n x| ≤ C)
    (hae : ∀ᵐ x ∂m, Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)))
    (hl : ∀ n, ∃ a : ℝ, Tendsto (fun i => ∫ x, p i x * ψ n x ∂m) l (𝓝 a)) :
    ∃ a : ℝ, Tendsto (fun i => ∫ x, p i x * φ x ∂m) l (𝓝 a) := by
  obtain rfl | hl' := l.eq_or_neBot
  · exact ⟨0, tendsto_bot⟩
  obtain ⟨D, hD⟩ := hb
  obtain ⟨C, hC⟩ := hC
  let u := fun n x => φ x - ψ n x
  have hu (n) : Measurable (u n) := hφ.sub (hψ n)
  have hbound (n x) : |u n x| ≤ D + C :=
    (abs_sub _ _).trans (add_le_add (hD x) (hC n x))
  have ht : Tendsto (fun n => ∫ x, |u n x| ∂m) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (F := fun n x => |u n x|)
      (f := fun _ => (0 : ℝ)) (fun _ => D + C)
      (fun n => (continuous_abs.measurable.comp (hu n)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        exact hbound n x) (hae.mono fun x hx => by
          simpa only [sub_self, abs_zero] using (hx.const_sub (φ x)).abs)
    simpa using h
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩)
  intro ε hε
  have hq := half_pos (half_pos hε)
  obtain ⟨δ, hδ, hs⟩ := small_pairing hp hm he (D + C) _ hq
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨a, ha⟩ := hl n
  refine ⟨Metric.ball a (ε / 2), ?_, fun x hx y hy => ?_⟩
  · change ∀ᶠ i in l, dist (∫ x, p i x * φ x ∂m) a < ε / 2
    filter_upwards [hm, hs (u n) (hu n) (hbound n) hn, Metric.tendsto_nhds.mp ha _ hq]
      with i hi herr hnear
    have hprod {f : Ω → ℝ} {K : ℝ} (hf : Measurable f) (hk : ∀ x, |f x| ≤ K) :
        Integrable (fun x => p i x * f x) m :=
      (integrable_of_integral_eq_one hi).mul_of_top_left (memLp_top_of_bound
        hf.aestronglyMeasurable K (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hk x))
    have hdist : dist (∫ x, p i x * φ x ∂m) (∫ x, p i x * ψ n x ∂m) < ε / 2 / 2 := by
      rw [Real.dist_eq, ← integral_sub (hprod hφ hD) (hprod (hψ n) (hC n))]
      simpa only [u, mul_sub] using herr
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hdist hnear).trans_eq (add_halves _))
  · exact (dist_triangle_right x y a).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)).trans_eq (add_halves _))

end JabinWang
