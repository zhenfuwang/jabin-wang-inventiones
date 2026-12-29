import JabinWang.JFA.ClosedKL
import JabinWang.JFA.Representative

/-!
# Continuous reference tests and normalized entropy on the product

The products are finite, but their phase volumes need not be finite.
The proof uses compact test functions in the full product space.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {N : ℕ}
  {p : ℝ → (Fin N → Y) → ℝ} {q : ℝ → Y → ℝ} {B T t : ℝ}

theorem tensor_congr [SigmaFinite m] {u v : Y → ℝ} (N : ℕ) (he : u =ᵐ[m] v) :
    productDensity N u =ᵐ[iid m N] productDensity N v := by
  have h (i : Fin N) : ∀ᵐ z ∂iid m N, u (z i) = v (z i) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => m) i).ae he
  filter_upwards [ae_all_iff.mpr h] with z hz
  simp only [productDensity,hz]

theorem particle_congr [SigmaFinite m] {u v : Y → ℝ} (w : (Fin N → Y) → ℝ)
    (he : u =ᵐ[m] v) : particleKL m w u = particleKL m w v :=
  congrArg (· / (N : ℝ≥0∞)) (densityKL_congr (ae_eq_refl w) (tensor_congr N he))

theorem DensityPath.tensor [SigmaFinite m] (hq : DensityPath m q T) (N : ℕ) :
    DensityPath (iid m N) (tensorRef N q) T := by
  refine ⟨?_,fun _ hs => (hq.density _ hs).tensor _⟩
  change Measurable (fun w : ℝ × (Fin N → Y) => ∏ i, q w.1 (w.2 i))
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  exact hq.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y]
  [IsLocallyFiniteMeasure m]

omit [FiniteDimensional ℝ Y] in
theorem DensityPath.testContinuity (hq : DensityPath m q T)
    (hc : ∀ z, ContinuousOn (fun s => q s z) (Icc 0 T))
    (hb : ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ B) : TestContinuity m q T := by
  intro ψ hd hs
  have hi : Integrable (fun z => B * ‖ψ z‖) m :=
    (hd.continuous.integrable_of_hasCompactSupport hs).norm.const_mul _
  have h : ContinuousOn (fun s => ∫ z, q s z * ψ z ∂m) (Icc 0 T) := by
    refine continuousOn_of_dominated (fun t ht =>
      ((hq.density t ht).measurable.mul hd.continuous.measurable).aestronglyMeasurable)
      ?_ hi (ae_of_all _ fun z => (hc z).mul continuousOn_const)
    intro s hst
    refine ae_of_all m fun z => ?_
    rw [norm_mul,Real.norm_of_nonneg ((hq.density _ hst).nonneg _)]
    exact mul_le_mul_of_nonneg_right (hb s hst z) (norm_nonneg _)
  exact h.congr fun s ht => (hq.density _ ht).integral _

theorem DensityPath.tensorContinuity (hq : DensityPath m q T) (N : ℕ)
    (hc : ∀ z, ContinuousOn (fun s => q s z) (Icc 0 T))
    (hb : ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ B) : TestContinuity (iid m N) (tensorRef N q) T := by
  refine (hq.tensor N).testContinuity (B := B^N) ?_ ?_
  · intro z
    exact continuousOn_finset_prod Finset.univ (fun i _ => hc (z i))
  · intro t ht z
    refine (Finset.prod_le_prod (s := Finset.univ) (fun i _ => (hq.density t ht).nonneg (z i))
      (fun i _ => hb t ht (z i))).trans_eq ?_
    simp

omit [IsLocallyFiniteMeasure m] in
/-- No entropy inequality is assumed at the exceptional time t. -/
theorem particle_closed_ac [SigmaFinite m] {ν : Measure (Fin N → Y)} [ν.IsAddHaarMeasure]
    (hac : iid m N ≪ ν) (hn : 0 < N) (hT : 0 < T)
    (hp : DensityPath (iid m N) p T) (hq : DensityPath m q T)
    (hP : TestContinuity (iid m N) p T) (hQ : TestContinuity (iid m N) (tensorRef N q) T)
    {A : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 T))
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      particleKL m (p s) (q s) ≠ ∞ ∧ (particleKL m (p s) (q s)).toReal ≤ A s)
    (ht : t ∈ Icc 0 T) :
    particleKL m (p t) (q t) ≠ ∞ ∧ (particleKL m (p t) (q t)).toReal ≤ A t := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  have hu := kl_closed hac hT hp (hq.tensor N)
    hP hQ (hA.mul (continuousOn_const (c := (N:ℝ)))) (t := t) (by
      filter_upwards [h] with s hs
      have hs' := hs.2
      rw [particleKL,ENNReal.toReal_div,ENNReal.toReal_natCast,div_le_iff₀ hN] at hs'
      exact ⟨finite_of_particleKL hs.1,hs'⟩) ht
  refine ⟨ENNReal.div_ne_top hu.1 (by exact_mod_cast hn.ne'),?_⟩
  rw [particleKL,ENNReal.toReal_div,ENNReal.toReal_natCast,div_le_iff₀ hN]
  exact hu.2

omit [IsLocallyFiniteMeasure m] in
theorem particle_closed [m.IsAddHaarMeasure] (hn : 0 < N) (hT : 0 < T)
    (hp : DensityPath (iid m N) p T) (hq : DensityPath m q T)
    (hP : TestContinuity (iid m N) p T) (hQ : TestContinuity (iid m N) (tensorRef N q) T)
    {A : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 T))
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      particleKL m (p s) (q s) ≠ ∞ ∧ (particleKL m (p s) (q s)).toReal ≤ A s)
    (ht : t ∈ Icc 0 T) :
    particleKL m (p t) (q t) ≠ ∞ ∧ (particleKL m (p t) (q t)).toReal ≤ A t :=
  particle_closed_ac Measure.AbsolutelyContinuous.rfl hn hT hp hq hP hQ hA h ht

end
end JabinWang.JFA
