import JabinWang.MorreyConstantLower

/-!
# Why the exponent enters the constant in Lemma 5
-/

namespace JabinWang
open MeasureTheory Morrey

/-- Even in dimension two a constant valid in Lemma 5 cannot be
uniform over all real q above dimension two. The examples are
continuous periodic functions, and the failure persists after removing
any exceptional null set of anchors. -/
theorem lemma5_requires_exponent {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ q : ℝ, 2 < q ∧ q < 2 + ε ∧
      ∃ (f : Cell 2 → ℝ) (g : Fin 2 → Cell 2 → ℝ),
        Continuous f ∧ TorusW11 f g ∧ representative f = f ∧
        Integrable (fun x => |weakGradientSize g x| ^ q) (torusVolume 2) ∧
        ¬ ∀ᵐ x ∂torusVolume 2, ∀ y,
          |f x - f y| ≤ C * ‖torusPoint (x-y)‖ *
            (maxPower q (weakGradientSize g) x).toReal ^ q⁻¹ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1000000 * C ^ 2) ε⁻¹)
  have h₁ := (le_max_left _ _).trans_lt hn
  have h₂ := (le_max_right _ _).trans_lt hn
  have hn' : 0 < n := Nat.cast_pos.mp ((inv_pos.mpr hε).trans h₂)
  have hq : nearExponent n < 2 + ε := by
    rw [nearExponent,add_lt_add_iff_left]
    exact (inv_lt_comm₀ (by positivity : 0 < (n:ℝ)+2) hε).mpr (by linarith only [h₂])
  exact ⟨nearExponent n,two_lt_near n,hq,coneSum n,coneGradient n,
    coneSum_continuous n,coneSum_w11 n,representative_cone n,
    conePower_integrable (two_lt_near n).le le_rfl,
    fun h => h₁.not_ge (cone_cost hn' (two_lt_near n).le le_rfl hC h)⟩
end JabinWang
