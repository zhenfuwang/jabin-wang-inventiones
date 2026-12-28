import JabinWang.MorreyConeOscillation

/-!
# A lower bound on every one-sided constant near the critical exponent
-/

namespace JabinWang
open MeasureTheory Set Filter Finset Morrey Inviscid
open scoped ENNReal NNReal Topology

namespace Morrey

noncomputable section

variable {m n : ℕ} {q A B C : ℝ} {x : Cell 2}
/-- Test the real inequality on continuous periodic representatives, with the
null set of possible exceptional anchors allowed to depend on the function. -/
def OneSided (q C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (f : Cell 2 → ℝ) (g : Fin 2 → Cell 2 → ℝ),
    Continuous f → TorusW11 f g → representative f = f →
    Integrable (fun x => |weakGradientSize g x| ^ q) (torusVolume 2) →
    ∀ᵐ x ∂torusVolume 2, ∀ y, |f x - f y| ≤ C * ‖torusPoint (x-y)‖ *
      (maxPower q (weakGradientSize g) x).toReal ^ q⁻¹

theorem oneSided_morrey (hq : 2 < q) : OneSided q (morreyConstant 2 q) := by
  have hd : ((2 : ℕ) : ℝ) < q := by simpa using hq
  refine ⟨morreyConstant_nonneg hd,fun f g _ h hr hi => ?_⟩
  filter_upwards [(lemma5 h (one_le_two.trans hq.le) hd hi).2.2.2.2] with x hx
  rw [hr] at hx
  exact hx.2

theorem OneSided.cost (h : OneSided q C) (hn : 0 < n)
    (hl : 2 ≤ q) (hu : q ≤ nearExponent n) : (n:ℝ) ≤ 1000000 * C ^ 2 :=
  cone_cost hn hl hu h.1 (h.2 (coneSum n) (coneGradient n) (coneSum_continuous n)
    (coneSum_w11 n) (representative_cone n) (conePower_integrable hl hu))

theorem oneSided_critical (C : ℝ) : ¬ OneSided 2 C := by
  intro h
  obtain ⟨n,hn⟩ := exists_nat_gt (1000000 * C ^ 2)
  exact hn.not_ge (h.cost (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn))
    le_rfl (two_lt_near n).le)

/-- The lower bound has order at least the inverse square root of
the distance of the exponent to the critical dimension. -/
theorem OneSided.lower (h : OneSided q C) (hq : 2 < q) :
    (q - 2)⁻¹ < 3 + 1000000 * C ^ 2 := by
  let n := ⌊(q - 2)⁻¹ - 2⌋₊
  have hn : (q - 2)⁻¹ - 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases hs : (q - 2)⁻¹ < 3
  · exact hs.trans_le (le_add_of_nonneg_right (by positivity))
  have hp : 0 < n := Nat.cast_pos.mp (show 0 < (n:ℝ) by linarith)
  have hu : q ≤ nearExponent n := by
    have hb : (n:ℝ) ≤ (q - 2)⁻¹ - 2 := Nat.floor_le (by linarith)
    have hd := (le_inv_comm₀ (sub_pos.mpr hq) (show 0 < (n:ℝ)+2 by positivity)).mpr
      (show (n:ℝ) + 2 ≤ (q - 2)⁻¹ by linarith)
    unfold nearExponent
    linarith only [hd]
  linarith only [hn,h.cost hp hq.le hu]

theorem tendsto_oneSided {D : ℝ → ℝ}
    (h : ∀ᶠ q in 𝓝[>] (2 : ℝ), OneSided q (D q)) : Tendsto D (𝓝[>] 2) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let R := 3 + 1000000 * b ^ 2
  have hR : 0 < R := by unfold R; positivity
  filter_upwards [h,Ioo_mem_nhdsGT (lt_add_of_pos_right 2 (inv_pos.mpr hR))] with q hq hq'
  by_contra! hb
  have h₁ := pow_le_pow_left₀ hq.1 hb.le 2
  have h₂ : R < (q - 2)⁻¹ := (lt_inv_comm₀ hR (sub_pos.mpr hq'.1)).mpr
    (by linarith only [hq'.2])
  change 3 + 1000000 * b ^ 2 < (q - 2)⁻¹ at h₂
  linarith only [h₁,h₂,hq.lower hq'.1]

theorem tendsto_morreyConstant : Tendsto (morreyConstant 2) (𝓝[>] 2) atTop :=
  tendsto_oneSided (eventually_mem_nhdsWithin.mono fun _ h => oneSided_morrey h)

end
end Morrey
end JabinWang
