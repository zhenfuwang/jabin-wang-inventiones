import JabinWang.JFA.SpecifiedLabel
import JabinWang.JFA.ConcentratedRows

/-!
# Entropic chaos alone does not imply full almost sure convergence

At each size n, with probability 1/(n+1) all outcomes are heads.
Otherwise they are independent fair coins. The law is exchangeable
and the per-particle KL tends to zero. Independent realizations across
sizes see the exceptional configuration infinitely often.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

abbrev Row (n : ℕ) := Fin n → Bool
abbrev Table := ∀ n, Row n

def rowLaw (n : ℕ) := lawOfDensity (iid coin n) (rare heads n)

instance (n : ℕ) : IsProbabilityMeasure (rowLaw n) :=
  (rare_density heads_density n).probability

def tableLaw := Measure.infinitePi rowLaw

instance : IsProbabilityMeasure tableLaw := by unfold tableLaw; infer_instance

def exceptional (n : ℕ) : Set (Row n) := {fun _ => true}

theorem exceptional_measurable (n : ℕ) : MeasurableSet (exceptional n) :=
  measurableSet_singleton _

theorem exceptional_lower (n : ℕ) : chance n ≤ (rowLaw n).real (exceptional n) := by
  have he : exceptional n = allIn {true} n := by
    ext z
    simp only [exceptional,allIn,mem_singleton_iff,mem_setOf_eq,funext_iff]
  rw [he]
  exact rare_lower heads_density (measurableSet_singleton _) (by
    intro z hz; cases z <;> simp_all [heads]) _

def occurs (n : ℕ) : Set Table := Function.eval n ⁻¹' exceptional n

theorem occurs_measurable (n : ℕ) : MeasurableSet (occurs n) :=
  (exceptional_measurable n).preimage (measurable_pi_apply n)

theorem occurs_mass (n : ℕ) : tableLaw (occurs n) = rowLaw n (exceptional n) :=
  (measurePreserving_eval_infinitePi rowLaw n).measure_preimage
    (exceptional_measurable n).nullMeasurableSet

theorem occurs_independent : iIndepSet occurs tableLaw :=
  independent_rows rowLaw exceptional_measurable

theorem occurs_frequently : ∀ᵐ ω ∂tableLaw, ∃ᶠ n in atTop, ω ∈ occurs n :=
  harmonic_events occurs_measurable occurs_independent fun n => by
    rw [occurs_mass]
    exact exceptional_lower n

theorem rare_chaos :
    Chaos coin (fun n _ => rare heads n) (fun _ _ => 1) 1 := by
  have ht := rare_entropy heads_density heads_entropy
  refine chaos_of_entropy (fun _ _ => unit_density coin) ?_ ?_
  · filter_upwards [ht.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn
    exact fun _ _ => dominated_of_particleKL (rare_density heads_density n)
      (unit_density coin) hn.ne
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le _)
      (Eventually.of_forall fun _ => iSup₂_le fun _ _ => le_rfl)

def fairLaw : ProbabilityMeasure Bool := ⟨coin,inferInstance⟩

theorem rare_failure : ∀ᵐ ω ∂tableLaw,
    ¬ Tendsto (fun n => sampleLaw fairLaw n (ω n)) atTop (𝓝 fairLaw) := by
  let φ : BoundedContinuousFunction Bool ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨heads,continuous_of_discreteTopology⟩
  filter_upwards [occurs_frequently] with ω hω
  intro h
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h φ
  have hm : (∫ b, φ b ∂(fairLaw : Measure Bool)) = 1 := heads_density.mass
  rw [hm] at ht
  obtain ⟨n,hn,hpos,hl⟩ := (hω.and_eventually ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))))).exists
  change (∫ b, heads b ∂(sampleLaw fairLaw n (ω n) : Measure Bool)) < 2 at hl
  rw [sampleLaw_coe _ hpos,integral_empirical _ heads_density.measurable,
    show ω n = fun _ => true from hn] at hl
  simp [heads,hpos.ne'] at hl

/-- The counterexample addresses the implication from chaos alone.
It makes no assertion about a specific flow or a nested coupling. -/
theorem rare_example :
    Chaos coin (fun n _ => rare heads n) (fun _ _ => 1) 1 ∧
    (∀ n, ExchangeableDensity coin (rare heads n)) ∧
    (∀ n, MeasurePreserving (Function.eval n) tableLaw (rowLaw n)) ∧
    ∀ᵐ ω ∂tableLaw, ¬ Tendsto (fun n => sampleLaw fairLaw n (ω n)) atTop (𝓝 fairLaw) :=
  ⟨rare_chaos,rare_symmetric coin heads,measurePreserving_eval_infinitePi rowLaw,rare_failure⟩

end
end JabinWang.JFA.Examples
