import JabinWang.SobolevAction

/-!
# Distributional convergence on the periodic Sobolev tests

For a uniformly bounded sequence in the negative Sobolev norm,
convergence on smooth periodic tests suffices for convergence on
every W^{1,1} test. No convergence of a choice of potentials is used.
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {F : ℕ → CellAction d ι}
  {p : Cell d → ℝ} {G : Fin d → Cell d → ℝ}

/-- Weak convergence on smooth tests with a uniform negative norm bound. -/
structure BoundedActionConvergence (F : ℕ → CellAction d ι) (A : CellAction d ι) : Prop where
  terms : ∀ n, NegSobolev (F n)
  limit : NegSobolev A
  bounded : ∃ B, ∀ n, negativeNorm (F n) ≤ B
  tests : ∀ a φ, PeriodicTest φ → Tendsto (fun n => F n a φ) atTop (𝓝 (A a φ))

theorem LpApproximation.integral_norm_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : ℕ → Ω → ℝ} {f : Ω → ℝ} (h : LpApproximation μ 1 g f) :
    Tendsto (fun n => ∫ x, ‖g n x - f x‖ ∂μ) atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.converges
  rw [ENNReal.toReal_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hi := memLp_one_iff_integrable.mp ((h.terms n).sub h.limit)
  dsimp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  rfl

theorem BoundedActionConvergence.sobolev (h : BoundedActionConvergence F A)
    (hp : TorusW11 p G) (a : ι) :
    Tendsto (fun n => sobolevAction (F n) a p) atTop (𝓝 (sobolevAction A a p)) := by
  obtain ⟨B, hb⟩ := h.bounded
  let D := fun m => ∑ j, ∫ x, ‖smoothSeq volume (G j) m x - G j x‖ ∂torusVolume d
  have hd (m) : 0 ≤ D m := sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  have hD : Tendsto D atTop (𝓝 0) := by
    have ht (j) := (smoothSeq_torus_L1 (hp.local_grad j)).integral_norm_sub
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun j _ => ht j)
  have ha : Tendsto (fun m => 2 * B * D m) atTop (𝓝 0) := by
    simpa only [mul_zero] using hD.const_mul (2 * B)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨m, hm, ht⟩ := ((ha.eventually (gt_mem_nhds he)).and
    (Metric.tendsto_nhds.mp (hp.tendsto h.limit a) _ he)).exists
  filter_upwards [Metric.tendsto_nhds.mp (h.tests a _ (hp.test m)) _ he] with n hn
  obtain ⟨C, hc, hle⟩ := (h.terms n).near
  have he' : dist (sobolevAction (F n) a p) (F n a (smoothSeq volume p m)) < ε / 3 := by
    rw [dist_comm, Real.dist_eq]
    exact (hp.approximation_bound hc a m).trans_lt
      ((mul_le_mul_of_nonneg_right (hle.trans (mul_le_mul_of_nonneg_left (hb n)
        (by norm_num))) (hd m)).trans_lt hm)
  have htri := dist_triangle (sobolevAction (F n) a p) (F n a (smoothSeq volume p m))
    (sobolevAction A a p)
  have htri' := dist_triangle (F n a (smoothSeq volume p m)) (A a (smoothSeq volume p m))
    (sobolevAction A a p)
  linarith only [htri, htri', he', hn, ht]

end JabinWang
