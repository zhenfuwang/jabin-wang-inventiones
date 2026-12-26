import JabinWang.PowerReflection
import JabinWang.ScoreObservation
import JabinWang.PairWeight
import JabinWang.TorusSobolev

/-!
# The logarithmic gradient as a weight on a pair

At one good time the score of the reference law is the logarithmic
gradient. Its weak derivative is a Hessian ratio minus a product of
scores. The second moment needed for pair translation follows from a
finite spatial power and the score of the observed law.
-/

namespace JabinWang.FirstOrder
open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {D : InteractionFields (Cell d) d} {r : Cell d → ℝ} {c G : ℝ}

/-- Data at a good reference time. The two finite Sobolev bounds are
existential because they are used only for integrability and convergence. -/
structure Slice (D : InteractionFields (Cell d) d) (r : Cell d → ℝ) (c G : ℝ) : Prop where
  continuous : Continuous r
  positive : 0 < c
  lower : ∀ x, c ≤ r x
  mass : (∫ x, r x ∂torusVolume d) = 1
  gradient : ∀ j x, |D.grad j x| ≤ G
  spatial : ∃ M, SpatialSobolev r D M
  power : ∃ A, CellLp (fun x => hessianSum D x ^ 2) A

abbrev row (k : Fin (d * d)) : Fin d := (finProdFinEquiv.symm k).1
abbrev col (k : Fin (d * d)) : Fin d := (finProdFinEquiv.symm k).2

/-- The reference probability law at this time. -/
noncomputable def law (r : Cell d → ℝ) : Measure (Cell d) :=
  (torusVolume d).withDensity (fun x => ENNReal.ofReal (r x))

noncomputable def score (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (j : Fin d) (x : Cell d) : ℝ := D.grad j x / r x

noncomputable def ratio (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (k : Fin (d * d)) (x : Cell d) : ℝ := D.hess k x / r x

noncomputable def slope (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (k : Fin (d * d)) (x : Cell d) : ℝ :=
  ratio D r k x - score D r (col k) x * score D r (row k) x

namespace Slice

theorem pos (h : Slice D r c G) (x) : 0 < r x := h.positive.trans_le (h.lower x)

theorem probability (h : Slice D r c G) : IsProbabilityMeasure (law r) :=
  isProbabilityMeasure_withDensity_of_mass (fun x => (h.pos x).le) h.mass

theorem change_law (h : Slice D r c G) (g : Cell d → ℝ) :
    (∫ x, g x ∂law r) = ∫ x, r x * g x ∂torusVolume d := by
  rw [law, integral_withDensity_eq_integral_toReal_smul h.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.pos _).le, smul_eq_mul]

theorem score_bound (h : Slice D r c G) (j x) : |score D r j x| ≤ G / c := by
  rw [score, abs_div, abs_of_pos (h.pos x)]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) h.positive (h.lower x)).trans
    (div_le_div_of_nonneg_right (h.gradient j x) h.positive.le)

theorem score_meas (h : Slice D r c G) (j) : Measurable (score D r j) :=
  (h.spatial.choose_spec.grad j).measurable.div h.continuous.measurable

theorem score_periodic (h : Slice D r c G) (j) (b : Fin d → ℤ) :
    Function.Periodic (score D r j) (fun i => (b i : ℝ)) :=
  fun x => congrArg₂ (· / ·) ((h.spatial.choose_spec.grad j).periodic b x)
    (h.spatial.choose_spec.density.periodic b x)

theorem ratio_meas (h : Slice D r c G) (k) : Measurable (ratio D r k) :=
  (h.spatial.choose_spec.hess k).measurable.div h.continuous.measurable

theorem slope_meas (h : Slice D r c G) (k) : Measurable (slope D r k) :=
  (h.ratio_meas k).sub ((h.score_meas _).mul (h.score_meas _))

theorem observation (h : Slice D r c G) : ScoreObservation (law r) id (score D r) := by
  haveI := h.probability
  refine ⟨measurable_id, fun hp => (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_of_ae hp), ?_, fun j => ?_⟩
  · intro j g hg
    have hs := h.spatial.choose_spec
    have hw := (torusPartial_iff hs.density (hs.grad j)).mpr (hs.weak.1 j) g hg
    rw [h.change_law, h.change_law]
    simp only [id_eq, score, ← mul_assoc, mul_div_cancel₀ _ (h.pos _).ne', hw, neg_neg]
  · exact (bounded_cell_comp (law r) measurable_id (h.score_meas j) (h.score_bound j)).integrable
      le_top

theorem derivative (h : Slice D r c G) (k) :
    WeakPartial volume (score D r (row k)) (slope D r k) (Pi.single (col k) 1) := by
  have hs := h.spatial.choose_spec
  exact (hs.weak.2 k).div (hs.weak.1 _) h.continuous (hs.grad _).local
    (hs.grad _).local (hs.hess k).local h.positive h.lower (h.gradient _)

theorem slope_local (h : Slice D r c G) (k) :
    LocallyIntegrable (slope D r k) volume := by
  have hi := (h.spatial.choose_spec.hess k).local
  have ht : LocallyIntegrable (ratio D r k) volume := by
    refine (hi.smul c⁻¹).mono (h.ratio_meas k).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [ratio, norm_div, Real.norm_of_nonneg (h.pos x).le, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr h.positive).le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) h.positive (h.lower x)
  refine ht.sub (bounded_cell_local ((h.score_meas _).mul (h.score_meas _))
    (G := (G / c) * (G / c)) ?_)
  intro x
  rw [abs_mul]
  exact mul_le_mul (h.score_bound _ _) (h.score_bound _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (h.score_bound (col k) x))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Cell d} {u : Fin d → Ω → ℝ}

theorem slope_square (h : Slice D r c G) (ho : ScoreObservation μ X u) (k) :
    ∃ C, ShiftSquare μ X (slope D r k) C := by
  have hi := ho.score.shiftSquare ho.measurable ho.ac ho.integrable h.power.choose_spec
  refine hi.of_le (A := c⁻¹) (B := (G / c) * (G / c)) ho.measurable (h.slope_meas k)
    (fun y => ae_of_all _ fun z => ?_)
  let x := X z + y
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [ratio, abs_div, abs_of_pos (h.pos _), inv_mul_eq_div]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) h.positive (h.lower x)).trans
      (div_le_div_of_nonneg_right ((hessianSum_entry D k x).trans (le_abs_self _)) h.positive.le)
  · rw [abs_mul]
    exact mul_le_mul (h.score_bound _ _) (h.score_bound _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (h.score_bound (col k) x))

theorem ratio_integrable (h : Slice D r c G) (ho : ScoreObservation μ X u) (k) :
    Integrable (fun z => ratio D r k (X z)) μ := by
  have hi := ho.score.shiftSquare ho.measurable ho.ac ho.integrable h.power.choose_spec
  obtain ⟨_, hr⟩ := hi.of_le (A := c⁻¹) (B := 0) ho.measurable (h.ratio_meas k)
    (fun y => ae_of_all _ fun z => by
      rw [ratio, abs_div, abs_of_pos (h.pos _), inv_mul_eq_div, add_zero]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) h.positive (h.lower _)).trans
        (div_le_div_of_nonneg_right ((hessianSum_entry D k _).trans (le_abs_self _)) h.positive.le))
  exact hr.zero.integrable ((h.ratio_meas k).comp ho.measurable)

end Slice
end JabinWang.FirstOrder
