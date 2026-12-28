import JabinWang.TorusMultiplier
import JabinWang.CoordinatePrimitive

/-!
# Comparison and characterization of absolute divergence potentials
-/

namespace JabinWang
open MeasureTheory Filter Set Real Finset
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {u k φ : Cell d → ℝ} {δ B C : ℝ}

theorem AbsolutePotential.test_estimate (h : AbsolutePotential k) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ φ, PeriodicTest φ →
      (∫ x, |k x| * φ x ∂torusVolume d) ≤
        B * (∫ x, |φ x| ∂torusVolume d) + C * testVariation φ := by
  obtain ⟨c,V,hv,he⟩ := h
  let A : CellAction d Unit := fun _ ψ =>
    (∫ x, |k x| * ψ x ∂torusVolume d) - c * (∫ x, ψ x ∂torusVolume d)
  have ha : IsPotential A (fun _ => V) := by
    intro _ φ hφ
    unfold A
    rw [he φ hφ,sub_right_comm,sub_self,zero_sub]
  let M := fun j => (eLpNorm (V j) ∞ (torusVolume d)).toReal
  have hM (j) : 0 ≤ M j := ENNReal.toReal_nonneg
  have hz : NegSobolev A := by
    refine ⟨∑ j, M j,ha.size_of_ae (sum_nonneg (fun j _ => hM j))
      (fun _ j => (hv j).aemeasurable) (fun _ j => ?_)⟩
    exact (cell_linf_bound (hv j)).mono fun _ hx =>
      hx.trans (single_le_sum (f := M) (fun i _ => hM i) (mem_univ j))
  refine ⟨|c|,negativeNorm A,abs_nonneg _,negativeNorm_nonneg _,fun φ hφ => ?_⟩
  have hb : c * (∫ x, φ x ∂torusVolume d) ≤ |c| * (∫ x, |φ x| ∂torusVolume d) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)))
  have hx := (le_abs_self (A () φ)).trans (hz.test_bound () hφ)
  exact le_trans (sub_le_iff_le_add'.mp hx) (add_le_add hb le_rfl)

/-- The converse includes unbounded k. Smooth majorants avoid testing
a distributional identity with the nonsmooth absolute value. -/
theorem AbsolutePotential.multiplier (h : AbsolutePotential k) (hi : Integrable k (torusVolume d)) :
    TorusMultiplier k := by
  obtain ⟨B,C,hB,hC,hb⟩ := h.test_estimate
  refine ⟨hi,B+C,add_nonneg hB hC,fun φ hφ => ?_⟩
  have ht : Tendsto (fun δ : ℝ =>
      B * ((∫ x, |φ x| ∂torusVolume d) + δ) + C * testVariation φ)
      (𝓝[>] 0) (𝓝 (B * (∫ x, |φ x| ∂torusVolume d) + C * testVariation φ)) := by
    have ha : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((ha.const_add (∫ x, |φ x| ∂torusVolume d)).const_mul B).add_const
      (C * testVariation φ)
  apply le_trans (b := B * (∫ x, |φ x| ∂torusVolume d) + C * testVariation φ)
  · refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hd : 0 < δ := hδ
    have ha := hφ.magnitude hd
    refine (integral_mono (hφ.integrable_mul_right hi).abs
      (ha.integrable_mul_right hi.abs) (fun x => ?_)).trans ((hb _ ha).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_smoothMagnitude _ _) (abs_nonneg _)
    · simp_rw [abs_of_pos (smoothMagnitude_pos hd _)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hφ.magnitude_mass hd) hB)
        (mul_le_mul_of_nonneg_left (hφ.magnitude_variation hd) hC)
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC)
      (integral_nonneg (fun _ => abs_nonneg _))) (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hB) (testVariation_nonneg _))

theorem torusMultiplier_iff :
    TorusMultiplier k ↔ Integrable k (torusVolume d) ∧ AbsolutePotential k :=
  ⟨fun h => ⟨h.integrable,h.absolutePotential⟩,fun h => h.2.multiplier h.1⟩

theorem AbsolutePotential.mono (h : AbsolutePotential k) (hi : Integrable k (torusVolume d))
    (hm : AEStronglyMeasurable u (torusVolume d)) (hle : ∀ᵐ x ∂torusVolume d, |u x| ≤ |k x|) :
    AbsolutePotential u :=
  ((h.multiplier hi).mono hm hle).absolutePotential

theorem LorentzBound.multiplier (h : LorentzBound (torusVolume d) d k B)
    (hd : 1 < d) : TorusMultiplier k :=
  (h.absolutePotential hd).multiplier (h.integrable hd)

theorem coordinate_multiplier {v : ℝ → ℝ} (hi : Integrable v (volume.restrict (Ico 0 1)))
    (j : Fin d) : TorusMultiplier (fun x : Cell d => v (x j)) :=
  (coordinate_absolutePotential hi j).multiplier (integrable_coordinate hi j)

end JabinWang
