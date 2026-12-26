import JabinWang.PeriodicCalculus

/-!
# The negative Sobolev norm in Definition 1

The index type distinguishes the scalar and vector cases. Only the
actions on smooth periodic tests enter the definition. The norm is the
infimum of essential bounds on the entries of a divergence potential.
-/

namespace JabinWang
open MeasureTheory Set

/-- The rows of a scalar or vector distribution on the periodic cell. -/
abbrev CellAction (d : ℕ) (ι : Type*) := ι → (Cell d → ℝ) → ℝ

variable {d : ℕ} {ι : Type*} {F : CellAction d ι} {B : ℝ}

/-- The sign convention is that a distributional derivative acts by
the negative derivative of the test. -/
def IsPotential (F : CellAction d ι) (V : ι → Fin d → Cell d → ℝ) : Prop :=
  ∀ i φ, PeriodicTest φ → F i φ =
    -(∑ j, ∫ x, V i j x * cellPartial j φ x ∂torusVolume d)

/-- Essential bounds on all entries, with the same bound for all rows. -/
def PotentialSize (F : CellAction d ι) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∃ V, IsPotential F V ∧
    ∀ i j, Measurable (V i j) ∧
      (∀ b : Fin d → ℤ, Function.Periodic (V i j) (fun l => (b l : ℝ))) ∧
      ∀ᵐ x ∂torusVolume d, |V i j x| ≤ B

def NegSobolev (F : CellAction d ι) : Prop := ∃ B, PotentialSize F B

noncomputable def negativeNorm (F : CellAction d ι) : ℝ :=
  sInf {B | PotentialSize F B}

theorem negativeNorm_nonneg (F : CellAction d ι) : 0 ≤ negativeNorm F :=
  Real.sInf_nonneg fun _ h => h.1

theorem PotentialSize.norm_le (h : PotentialSize F B) : negativeNorm F ≤ B :=
  csInf_le ⟨0, fun _ hg => hg.1⟩ h

theorem NegSobolev.test_bound (h : NegSobolev F) (i : ι) {φ : Cell d → ℝ}
    (hφ : PeriodicTest φ) : |F i φ| ≤
      negativeNorm F * ∑ j, ∫ x, ‖cellPartial j φ x‖ ∂torusVolume d := by
  let C := ∑ j, ∫ x, ‖cellPartial j φ x‖ ∂torusVolume d
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  have ha (b : ℝ) (hb : PotentialSize F b) : |F i φ| ≤ b * C := by
    obtain ⟨_, V, hV, hsize⟩ := hb
    rw [hV i φ hφ, abs_neg]
    unfold C
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((hφ.partial j).integrable.norm.const_mul b)
    filter_upwards [(hsize i j).2.2] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  by_cases hz : C = 0
  · obtain ⟨b, hb⟩ := h
    change |F i φ| ≤ negativeNorm F * C
    simpa only [hz, mul_zero] using ha b hb
  exact (div_le_iff₀ (lt_of_le_of_ne hc (Ne.symm hz))).mp
    (le_csInf (show {b | PotentialSize F b}.Nonempty from h)
      (fun b hb => (div_le_iff₀ (lt_of_le_of_ne hc (Ne.symm hz))).mpr (ha b hb)))

/-- Near minimizers also exist at norm zero. In that case the action
vanishes on every test, so the zero potential attains the infimum. -/
theorem NegSobolev.near (h : NegSobolev F) :
    ∃ B, PotentialSize F B ∧ B ≤ 2 * negativeNorm F := by
  rcases (negativeNorm_nonneg F).eq_or_lt with hz | hpos
  · refine ⟨0, ⟨le_rfl, fun _ _ _ => 0, ?_, ?_⟩, by rw [← hz, mul_zero]⟩
    · intro i φ hφ
      have ha := h.test_bound i hφ
      rw [← hz, zero_mul, abs_nonpos_iff] at ha
      simp [ha]
    · exact fun i j => ⟨measurable_const, fun _ _ => rfl, by simp⟩
  obtain ⟨b, hb, hlt⟩ := exists_lt_of_csInf_lt
    (show {b | PotentialSize F b}.Nonempty from h)
    (show negativeNorm F < 2 * negativeNorm F by linarith)
  exact ⟨b, hb, hlt.le⟩

end JabinWang
