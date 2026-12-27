import Checks.LabelSymmetry
import Checks.SingularTheorem
import JabinWang.ClosedChaos

/-!
# A labeled defect at the terminal time

Only one coordinate is biased, and only on the last slice. The laws
remain normalized at every time and are exchangeable almost everywhere.
The error of a given label is bounded below independently of N if
one uses an ordinary supremum for these arbitrary versions.
-/

namespace JabinWang.Checks.TerminalLabels
open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable def flow (t : ℝ) (N : ℕ) (s : ℝ) (x : Fin N → Cell 2) : ℝ :=
  if h : 0 < N then if s = t then biasedParticle ⟨0, h⟩ x else 1 else 1

noncomputable def defect : ℝ≥0∞ :=
  eLpNorm (productDensity 1 strip - productDensity 1 (fun _ : Cell 2 => 1)) 1
    (Measure.pi fun _ => torusVolume 2)

theorem defect_pos : 0 < defect := by
  refine pos_of_ne_zero fun hz => ?_
  let p := productDensity 1 strip
  let r := fun _ : Cell 2 => (1 : ℝ)
  have hm : Measurable (p - productDensity 1 r) :=
    (measurable_productDensity 1 strip_measurable).sub (measurable_productDensity 1 measurable_const)
  have he := (eLpNorm_eq_zero_iff hm.aestronglyMeasurable one_ne_zero).mp hz
  have h0 : particleKL (torusVolume 2) p r = 0 := by
    refine (particleKL_eq_zero_iff (ae_of_all _ fun x =>
      Finset.prod_nonneg fun _ _ => strip_nonneg _) (integral_productDensity 1 strip_mass)
      (ae_of_all _ fun _ => zero_le_one) (by simp)).mpr ?_
    exact he.mono fun x hx => sub_eq_zero.mp hx
  rw [show particleKL (torusVolume 2) p r = 2 from strip_entropy one_pos] at h0
  norm_num at h0

variable {N : ℕ} {t : ℝ}

theorem version (ht : 0 < t) (hn : 0 < N) :
    ParticleVersion (fun _ _ => 1) (flow t N) t ∧ ExchangeableOn (flow t N) t := by
  have hne : ∀ᵐ s ∂volume.restrict (Icc 0 t), s ≠ t :=
    ae_restrict_of_ae (by simp [ae_iff])
  refine ⟨⟨measurable_const, ?_, ?_, ?_⟩, ?_⟩
  · unfold Function.uncurry flow
    simp only [dif_pos hn]
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (strip_measurable.comp ((measurable_pi_apply _).comp measurable_snd)) measurable_const
  · exact ae_of_all _ fun x => by simp [flow, hn, ht.ne]
  · filter_upwards [hne] with s hs
    exact ae_of_all _ fun x => by simp [flow, hn, hs]
  · filter_upwards [hne] with s hs
    intro e
    exact ae_of_all _ fun x => by simp [flow, hn, hs]

theorem assigned (t : ℝ) (hn : 0 < N) :
    (∀ s x, 0 ≤ flow t N s x) ∧ (∀ s, (∫ x, flow t N s x ∂Measure.pi fun _ => torusVolume 2) = 1) ∧
    (1 < N → ¬ ExchangeableDensity (torusVolume 2) (flow t N t)) ∧
    defect ≤ marginalError (torusVolume 2) 1 (flow t N t) (fun _ => 1) := by
  have he : flow t N t = biasedParticle ⟨0, hn⟩ := by ext; simp [flow, hn]
  rw [he]
  refine ⟨?_, ?_, fun h => (labeled_marginal_exceeds_joint h ⟨0, hn⟩).2.2.2.2, ?_⟩
  · intro s x
    simp only [flow, dif_pos hn]
    split
    · exact strip_nonneg _
    · exact zero_le_one
  · intro s
    by_cases hs : s = t
    · rw [hs, he, biasedParticle_mass]
    · simp [flow, hn, hs]
  · unfold defect
    rw [← biasedParticle_marginal (⟨0, hn⟩ : Fin N)]
    exact marginal_le_error _

/-- Even a normalized flow with the correct initial law and exact
diffusivity can fail the naive time supremum conclusion for a single
label. The selected flow has zero error at every order and time. -/
theorem counterexample (ht : 0 < t) :
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let F := shearField singularProfile
    (∀ N, 0 < N → EntropySolution (flow t N) shearBasis F 0 lineKernel 1 t ∧
      ExchangeableOn (flow t N) t ∧ particleKL (torusVolume 2) (flow t N 0) (r 0) = 0) ∧
    (¬ Tendsto (fun N => intervalMarginalError 1 (flow t N) r t) atTop (𝓝 0)) ∧
    ∃ v q, SelectedFamily (flow t) q r v shearBasis F 0 lineKernel t 1 1 (fun _ => 1) ∧
      ∀ N, 0 < N → (∀ s ∈ Icc 0 t, ExchangeableDensity (torusVolume 2) (q N s)) ∧
        intervalKL (q N) v t = 0 ∧ ∀ k, 0 < k → intervalMarginalError k (q N) v t = 0 := by
  intro r F
  have hsol (N) (hn : 0 < N) : EntropySolution (flow t N) shearBasis F 0 lineKernel 1 t :=
    ⟨0, (lineKernel_theorem1 hn ht zero_lt_one).2.2.1.toCompactEntropySolution.congr
      (version ht hn).1⟩
  have hi (N) (hn : 0 < N) : particleKL (torusVolume 2) (flow t N 0) (r 0) = 0 := by
    rw [← particleKL_congr (version ht hn).1.initial (ae_eq_refl (r 0))]
    simp [particleKL, densityKL, productDensity, r]
  refine ⟨fun N hn => ⟨hsol N hn, (version ht hn).2, hi N hn⟩, ?_, ?_⟩
  · intro h
    refine defect_pos.not_ge (ge_of_tendsto h ?_)
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (assigned t hn).2.2.2.trans (le_iSup₂_of_le t (right_mem_Icc.mpr ht.le) le_rfl)
  obtain ⟨v, q, h⟩ := theorem1_family ht zero_lt_one zero_lt_one
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current 1).1 (uniform_reference 2 t)
    (lineKernel_theorem1 one_pos ht zero_lt_one).2.1
    (τ := fun _ => 1) (fun _ _ => zero_lt_one) hsol
  refine ⟨v, q, h, fun N hn => ?_⟩
  obtain ⟨hp, he⟩ := version ht hn
  have hfin := (hi N hn).trans_ne ENNReal.zero_ne_top
  have hz : intervalKL (q N) v t = 0 := by
    rw [(h.suprema hn hfin).1]
    apply le_antisymm _ (zero_le _)
    apply essSup_le_of_ae_le
    filter_upwards [hp.agree] with s hs
    change particleKL (torusVolume 2) (flow t N s) (r s) ≤ 0
    rw [← particleKL_congr hs (ae_eq_refl (r s))]
    simp [particleKL, densityKL, productDensity, r]
  refine ⟨fun s hs => h.exchangeable hn hfin he hs, hz, fun k hk => ?_⟩
  have hb := h.marginal_bound hn hfin he hk
  rw [hz, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at hb
  exact le_antisymm hb (zero_le _)

end JabinWang.Checks.TerminalLabels
