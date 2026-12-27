import Checks.TerminalLabels
import JabinWang.TensorMarginal
import JabinWang.Theorem1Initial

/-!
# A countable change approaching the initial time

At times 1/(n+1) all particles are independently drawn from a strip.
The assigned laws are exchangeable and normalized at every time.
The raw L¹ limit fails, while the essential limit and the ordinary
limit of the common selection both attain the initial density.
-/

namespace JabinWang.Checks.InitialLabels
open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable def time (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

noncomputable def flow (N : ℕ) (s : ℝ) : (Fin N → Cell 2) → ℝ := by
  classical
  exact if s ∈ range time then productDensity N strip else fun _ => 1

variable {N : ℕ} {t : ℝ}

theorem initial (N : ℕ) : flow N 0 = fun _ => 1 := by
  have hz : 0 ∉ range time := by
    rintro ⟨n, hn⟩
    exact (show 0 < time n by unfold time; positivity).ne' hn
  simp [flow, hz]

theorem assigned (N : ℕ) (s : ℝ) :
    (∀ x, 0 ≤ flow N s x) ∧ (∫ x, flow N s x ∂Measure.pi fun _ => torusVolume 2) = 1 ∧
      ExchangeableDensity (torusVolume 2) (flow N s) := by
  unfold flow
  split
  · exact ⟨fun _ => Finset.prod_nonneg fun _ _ => strip_nonneg _,
      integral_productDensity N strip_mass, productDensity_exchangeable _ _ _⟩
  · exact ⟨fun _ => zero_le_one, by simp, fun _ => ae_eq_refl _⟩

theorem version (N : ℕ) (t : ℝ) : ParticleVersion (fun _ _ => 1) (flow N) t := by
  have hc := countable_range time
  have ha : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ range time := by
    simp only [ae_iff, not_not, setOf_mem_eq]
    exact hc.measure_zero volume
  refine ⟨measurable_const, ?_, by rw [initial], ?_⟩
  · classical
    unfold Function.uncurry flow
    simp only [ite_apply]
    exact Measurable.ite (measurable_fst hc.measurableSet)
      ((measurable_productDensity N strip_measurable).comp measurable_snd) measurable_const
  · filter_upwards [ae_restrict_of_ae ha] with s hs
    simp [flow, hs]

theorem no_limit (hN : 0 < N) (ht : 0 < t) :
    ¬ Tendsto (fun u => eLpNorm (flow N u - flow N 0) 1 (Measure.pi fun _ => torusVolume 2))
      (𝓝[Icc 0 t] 0) (𝓝 0) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume 2)
  let p := productDensity N strip
  let r := fun _ : Cell 2 => (1 : ℝ)
  have hl : Tendsto time atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlt : Tendsto time atTop (𝓝[Icc 0 t] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hl, ?_⟩
    filter_upwards [hl.eventually (gt_mem_nhds ht)] with n hn
    exact ⟨by unfold time; positivity, le_of_lt hn⟩
  intro h
  have he (n) : flow N (time n) = p := by simp [flow, p]
  have hzero : eLpNorm (p - productDensity N r) 1 m = 0 := by
    refine tendsto_nhds_unique (f := fun _ : ℕ => eLpNorm (p - productDensity N r) 1 m)
      (tendsto_const_nhds (f := (atTop : Filter ℕ))) ?_
    refine (h.comp hlt).congr' (Eventually.of_forall fun n => ?_)
    have hr : productDensity N r = fun _ => 1 := by ext; simp [productDensity, r]
    simp only [Function.comp_apply, he, initial, hr, m]
  have hm : Measurable (p - productDensity N r) :=
    (measurable_productDensity N strip_measurable).sub (measurable_productDensity N measurable_const)
  have heq := (eLpNorm_eq_zero_iff hm.aestronglyMeasurable one_ne_zero).mp hzero
  have hkl : particleKL (torusVolume 2) p r = 0 := by
    refine (particleKL_eq_zero_iff (ae_of_all _ fun x =>
      Finset.prod_nonneg fun _ _ => strip_nonneg _) (integral_productDensity N strip_mass)
      (ae_of_all _ fun _ => zero_le_one) (by simp)).mpr ?_
    exact heq.mono fun x hx => sub_eq_zero.mp hx
  rw [show particleKL (torusVolume 2) p r = 2 from strip_entropy hN] at hkl
  norm_num at hkl

theorem strong (hN : 0 < N) (ht : 0 < t) :
    let F := shearField singularProfile
    EntropySolution (flow N) shearBasis F 0 lineKernel 1 t ∧
    ∃ q w, EndpointSolution (flow N) q w shearBasis F 0 lineKernel 1 t ∧
      StrongTraceAt (flow N) q t 0 (flow N 0) := by
  intro F
  have hs : EntropySolution (flow N) shearBasis F 0 lineKernel 1 t :=
    ⟨0, (lineKernel_theorem1 hN ht zero_lt_one).2.2.1.toCompactEntropySolution.congr
      (version N t)⟩
  have hi : absoluteKL (Measure.pi fun _ => torusVolume 2) (flow N 0) ≠ ∞ := by
    rw [initial]
    simp [absoluteKL, densityKL]
  obtain ⟨q, w, hq, ht', _⟩ := theorem1_initial hN ht zero_lt_one
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current N).1 hi hs
  exact ⟨hs, q, w, hq, ht'⟩

end JabinWang.Checks.InitialLabels
