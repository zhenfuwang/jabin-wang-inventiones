import JabinWang.InviscidDivergence

/-!
# Inequality (15) including zero particle diffusivity

The energy remains an extended nonnegative real. Finite initial
entropy makes the entropy finite at every good time. The unweighted
Fisher information need not be finite when the diffusion vanishes.
-/

namespace JabinWang
open MeasureTheory Set Inviscid
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ} {t s L τ : ℝ}

namespace FunctionDissipation

theorem finite (hd : FunctionDissipation ρ w f D τ s)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    absoluteKL (Measure.pi fun _ => torusVolume d) (ρ s) ≠ ∞ ∧
      ENNReal.ofReal τ * totalFisher ρ w s ≠ ∞ := by
  apply ENNReal.add_ne_top.mp
  intro hinf
  dsimp only [FunctionDissipation] at hd
  rw [← EReal.coe_ennreal_toReal h0, ← EReal.coe_sub, ← EReal.coe_sub,
    hinf, EReal.coe_ennreal_top, top_le_iff] at hd
  exact EReal.coe_ne_top _ hd

variable [InnerProductSpace ℝ E] {e : Fin d → E} {F : Cell d → E}

theorem real_bound (hd : FunctionDissipation ρ w f D τ s) (h : ProbabilityData ρ t)
    (hs : s ∈ Icc 0 t) (hτ : 0 ≤ τ) (hF : BoundedDivergence F f e)
    (hm : Measurable D) (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    (absoluteKL m (ρ s)).toReal + τ * (totalFisher ρ w s).toReal ≤
      (absoluteKL m (ρ 0)).toReal - ∫ z, totalDiv f D z ∂particleLaw m ρ s := by
  intro m
  obtain ⟨ha, hi⟩ := hd.finite h0
  have he := (totalDiv_integral h hs hF hm hb hz).2.1
  dsimp only [FunctionDissipation] at hd
  rw [← EReal.coe_ennreal_toReal h0, ← EReal.coe_sub, ← EReal.coe_sub,
    ← EReal.coe_ennreal_toReal (ENNReal.add_ne_top.mpr ⟨ha, hi⟩), EReal.coe_le_coe_iff,
    ENNReal.toReal_add ha hi, ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ, sub_sub, ← he] at hd
  exact hd

/-- Display (15), with the full Fisher coefficient and no lower
bound on the particle diffusivity. -/
theorem energy (hd : FunctionDissipation ρ w f D τ s) (h : ProbabilityData ρ t)
    (hs : s ∈ Icc 0 t) (hτ : 0 ≤ τ) (hF : BoundedDivergence F f e)
    (hm : Measurable D) (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    absoluteKL m (ρ s) + ENNReal.ofReal τ * totalFisher ρ w s ≤
      absoluteKL m (ρ 0) + ENNReal.ofReal (N * s * (divergenceSize f + L)) := by
  intro m
  by_cases h0 : absoluteKL m (ρ 0) = ∞
  · simp [h0]
  obtain ⟨ha, hi⟩ := hd.finite h0
  have he := hd.real_bound h hs hτ hF hm hb hz h0
  have hle := (totalDiv_integral h hs hF hm hb hz).2.2
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨ha, hi⟩)
    (ENNReal.add_ne_top.mpr ⟨h0, ENNReal.ofReal_ne_top⟩), ENNReal.toReal_add ha hi,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ, ENNReal.toReal_add h0 ENNReal.ofReal_ne_top]
  dsimp only at he
  rw [sub_eq_add_neg] at he
  exact he.trans (add_le_add_left ((neg_le_abs _).trans
    (hle.trans_eq (ENNReal.toReal_ofReal ((abs_nonneg _).trans hle)).symm)) _)

end FunctionDissipation
end JabinWang
