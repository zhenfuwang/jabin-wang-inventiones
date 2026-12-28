import JabinWang.ExistencePopulationLimit

/-!
# Bounded truncations and control of their tails in the projected law
-/

namespace JabinWang
namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} {U : Ultrafilter ι}
  {v : Population N d T} {q : ι → Population N d T}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {π : SpaceTime N d → X} {g : X → ℝ} {k : SpaceTime N d → ℝ}

/-- The cutoff at zero vanishes identically. Each other cutoff keeps
the original speed strictly below the chosen threshold. -/
noncomputable def truncate (g : X → ℝ) (n : ℕ) (x : X) :=
  if ‖g x‖ < n then g x else 0

theorem truncate_measurable (hg : Measurable g) (n : ℕ) :
    Measurable (truncate g n) :=
  hg.ite (measurableSet_lt hg.norm measurable_const) measurable_const

omit [MeasurableSpace X] in
theorem truncate_bound (g : X → ℝ) (n : ℕ) (x : X) : ‖truncate g n x‖ ≤ n := by
  unfold truncate
  split
  · exact le_of_lt (by assumption)
  simp

theorem truncate_top (hg : Measurable g) (n : ℕ) (ν : Measure X) :
    MemLp (truncate g n) ∞ ν :=
  memLp_top_of_bound (truncate_measurable hg n).aestronglyMeasurable _
    (ae_of_all _ (truncate_bound g n))

omit [MeasurableSpace X] in
theorem truncate_zero (g : X → ℝ) : truncate g 0 = 0 := by
  funext x
  simp [truncate]

theorem truncate_integrable (hg : Measurable g) (hi : Integrable g ν) (n : ℕ) :
    Integrable (truncate g n) ν := by
  refine hi.mono (truncate_measurable hg n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  unfold truncate
  split <;> simp

theorem truncate_tail (hg : Measurable g) (hi : Integrable g ν) :
    Tendsto (fun n => ∫ y, ‖g y - truncate g n y‖ ∂ν) atTop (𝓝 0) := by
  have hh (n : ℕ) (y) : ‖g y - truncate g n y‖ ≤ ‖g y‖ := by
    unfold truncate
    split <;> simp
  have hl (y) : Tendsto (fun n => ‖g y - truncate g n y‖) atTop (𝓝 (0:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ‖g y‖)] with n hn
    simp only [truncate,if_pos hn,sub_self,norm_zero]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun y => ‖g y‖) (fun n => (hg.sub (truncate_measurable hg n)).norm.aestronglyMeasurable)
    hi.norm (fun n => ae_of_all _ fun y => by simpa using hh n y)
    (ae_of_all _ hl)

end Existence

end JabinWang
