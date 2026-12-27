import JabinWang.ExistenceState

/-!
# Bounded tests recovering both costs
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*}

structure Weight (μ : Measure Ω) (a : Ω → ℝ) : Prop where
  measurable : Measurable a
  bounded : MemLp a ∞ μ
  nonneg : 0 ≤ᵐ[μ] a

theorem Weight.one [IsFiniteMeasure μ] : Weight μ (fun _ => 1) :=
  ⟨measurable_const, memLp_const _, ae_of_all _ fun _ => zero_le_one⟩

theorem bounded_product {a b : Ω → ℝ} (ha : MemLp a ∞ μ) (hb : MemLp b ∞ μ) :
    MemLp (fun x => a x * b x) ∞ μ := hb.mul' ha

namespace State

variable (v : State μ J)

noncomputable def logCut (n : ℕ) (x : Ω) : ℝ :=
  if v.p x = 0 then -(n : ℝ) else if |Real.log (v.p x)| ≤ n then Real.log (v.p x) else 0

noncomputable def scoreCut (j : J) (n : ℕ) (x : Ω) : ℝ :=
  if |v.w j x / v.p x| ≤ n then v.w j x / v.p x else 0

theorem logCut_measurable (n : ℕ) : Measurable (v.logCut n) :=
  Measurable.ite (measurableSet_eq_fun v.measurable measurable_const) measurable_const
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp v.measurable.log)
      measurable_const) v.measurable.log measurable_const)

theorem logCut_bound (n : ℕ) (x : Ω) : |v.logCut n x| ≤ n := by
  unfold logCut
  split_ifs with hz hl
  · simp
  · exact hl
  · simp

theorem logCut_top (n : ℕ) : MemLp (v.logCut n) ∞ μ :=
  memLp_top_of_bound (v.logCut_measurable n).aestronglyMeasurable n
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (v.logCut_bound n x))

theorem logCut_exp (n : ℕ) : MemLp (fun x => Real.exp (v.logCut n x)) ∞ μ := by
  refine memLp_top_of_bound (v.logCut_measurable n).exp.aestronglyMeasurable (Real.exp n)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (v.logCut_bound n x))

theorem scoreCut_top (j : J) (n : ℕ) : MemLp (v.scoreCut j n) ∞ μ := by
  have hm := (v.field j).div v.measurable
  have hu : Measurable (v.scoreCut j n) :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)
      hm measurable_const
  refine memLp_top_of_bound hu.aestronglyMeasurable n (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  unfold scoreCut
  split
  · assumption
  simp

theorem logCut_nonneg (n : ℕ) (x : Ω) :
    0 ≤ v.p x * v.logCut n x + (1 - Real.exp (v.logCut n x)) := by
  unfold logCut
  split_ifs with hz hl
  · rw [hz, zero_mul, zero_add, sub_nonneg, Real.exp_le_one_iff]
    simp
  · rw [entropy_eq ((v.nonneg x).lt_of_ne (Ne.symm hz))]
    exact v.H_nonneg x
  simp

theorem scoreCut_nonneg (j : J) (n : ℕ) (x : Ω) :
    0 ≤ v.w j x * (2 * v.scoreCut j n x) - v.p x * v.scoreCut j n x ^ 2 := by
  unfold scoreCut
  split
  · rw [action_eq]
    exact v.I_nonneg j x
  simp

theorem logCut_limit (x : Ω) :
    Tendsto (fun n => v.p x * v.logCut n x + (1 - Real.exp (v.logCut n x)))
      atTop (𝓝 (v.H x)) := by
  by_cases hz : v.p x = 0
  · have h : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa [logCut, hz, H, entropy] using h.const_sub 1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop |Real.log (v.p x)|)] with n hn
  simp only [logCut, if_neg hz, if_pos hn]
  exact (entropy_eq ((v.nonneg x).lt_of_ne (Ne.symm hz))).symm

theorem scoreCut_limit (j : J) (x : Ω) :
    Tendsto (fun n => v.w j x * (2 * v.scoreCut j n x) - v.p x * v.scoreCut j n x ^ 2)
      atTop (𝓝 (v.I j x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop |v.w j x / v.p x|)] with n hn
  simp only [scoreCut, if_pos hn]
  exact (action_eq _ _).symm

end State

end JabinWang.Existence
