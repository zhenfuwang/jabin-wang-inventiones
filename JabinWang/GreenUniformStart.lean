import JabinWang.GreenIntegrability

/-!
# Occupation bounds for a uniform transverse initial law
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

theorem lap_mean (hu : PeriodicTest u) : (∫ y, lap u y ∂torusVolume m) = 0 := by
  unfold lap
  rw [integral_finset_sum _ fun j _ => test_integrable _ ((hu.partial j).partial j)]
  exact Finset.sum_eq_zero fun j _ => (hu.partial j).integral_partial j

/-- Stationary volume supplies a reference occupation for the
comparison theorem, with unit horizon and unit cutoff bound. -/
theorem volume_transport (m : ℕ) : Transport (torusVolume m) (torusVolume m) 1 1 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · intro u hu hn
    unfold lower
    simp only [one_mul]
    rw [integral_sub (f := fun x => -lap u x) (lap_integrable _ hu).neg (slope_integrable _ hu),
      integral_neg, lap_mean hu, neg_zero]
    exact (sub_le_self _ (integral_nonneg (slope_nonneg u))).trans (integral_nonneg hn)
  intro u hu _
  unfold upper
  simp only [one_mul]
  rw [integral_add (g := fun x => slope u x + u x) (lap_integrable _ hu).abs ((slope_integrable _ hu).add (test_integrable _ hu)),
    integral_add (slope_integrable _ hu) (test_integrable _ hu)]
  exact (le_add_of_nonneg_left (integral_nonneg (slope_nonneg u))).trans
    (le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _))

theorem uniform_start (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Cell m)) [IsFiniteMeasure μ], μ ≪ torusVolume m →
      Transport (torusVolume m) μ σ B T → μ ≤ ENNReal.ofReal C • torusVolume m := by
  obtain ⟨A,D,hA,hD,he⟩ := comparison hm hσ hB hT one_pos zero_le_one zero_le_one
  refine ⟨A+D, add_pos hA hD, ?_⟩
  intro μ _ ha h
  rw [ENNReal.ofReal_add hA.le hD.le,add_smul]
  exact he _ _ _ ha Measure.AbsolutelyContinuous.rfl h (volume_transport m)

theorem integrable_uniform_start [IsFiniteMeasure μ] {g : Cell m → ℝ}
    (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (ha : μ ≪ torusVolume m) (h : Transport (torusVolume m) μ σ B T)
    (hg : Integrable g (torusVolume m)) : Integrable g μ :=
  h.integrable hm hσ hB hT one_pos zero_le_one zero_le_one ha
    Measure.AbsolutelyContinuous.rfl (volume_transport m) hg hg

end Shear.Green

end

end JabinWang
