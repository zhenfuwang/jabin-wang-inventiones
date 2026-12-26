import JabinWang.FisherTime

/-!
# Energy estimates from the entropy dissipation inequality

The bounded field `w` represents the empirical average of a bounded
potential for the interaction divergence. Its pairing with the particle
score is the contribution of the empirical divergence after integration
by parts. This gives (9) from (8) and controls the coefficient in (31).
-/

namespace JabinWang
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] {N : ℕ}
  {ν : Measure Y} {ρ : ℝ → Y → ℝ} {t β σN D K G E₀ : ℝ}
  {u v w : Fin N → ℝ × Y → E}

/-- A bounded field has energy at most `N t G²` under a unit mass flow. -/
theorem scoreEnergy_le_of_bound [SigmaFinite ν] (ht : 0 ≤ t)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂ν) = 1)
    (hv : ∀ i, MemLp (v i) 2 (particleLaw ν ρ t))
    (hb : ∀ i s, s ∈ Icc 0 t → ∀ x, ‖v i (s, x)‖ ≤ G) :
    scoreEnergy (particleLaw ν ρ t) v ≤ N * t * G ^ 2 := by
  by_cases hn : N = 0
  · subst N
    simp [scoreEnergy]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsp (s : ℝ) (hs : s ∈ Icc 0 t) : spatialFisher ν ρ v s ≤ G ^ 2 := by
    apply (div_le_iff₀ hN).mpr
    have hi (i : Fin N) : (∫ x, ρ s x * ‖v i (s, x)‖ ^ 2 ∂ν) ≤ G ^ 2 := by
      have h := (integrable_of_integral_eq_one (hmass s hs)).mul_const (G ^ 2)
      refine (integral_mono_of_nonneg
        (ae_of_all _ fun x => mul_nonneg (hρ s x) (sq_nonneg _)) h ?_).trans_eq ?_
      · exact ae_of_all _ fun x => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hb i s hs x) _) (hρ s x)
      · rw [integral_mul_const, hmass s hs, one_mul]
    refine (sum_le_sum fun i _ => hi i).trans_eq ?_
    simp [mul_comm]
  obtain ⟨he, hi⟩ := scoreEnergy_eq_integral_spatialFisher ht hm hρ hv
  have h := intervalIntegral.integral_mono_on ht hi
    (intervalIntegrable_const (c := G ^ 2)) hsp
  rw [← he, intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_le_iff₀ hN] at h
  exact h.trans_eq (by ring)

variable [InnerProductSpace ℝ E]

/-- Young's inequality with the lower diffusivity as the free parameter. -/
theorem scoreCross_young {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Fin N → Ω → E} (hβ : 0 < β)
    (ha : ∀ i, MemLp (a i) 2 μ) (hb : ∀ i, MemLp (b i) 2 μ) :
    scoreCross μ a b ≤ β / 2 * scoreEnergy μ a + scoreEnergy μ b / (2 * β) := by
  have h := (le_abs_self _).trans (abs_scoreCross_le
    (u := fun i x => β • a i x) (fun i => (ha i).const_smul β) hb)
  have h₁ : scoreCross μ (fun i x => β • a i x) b = β * scoreCross μ a b := by
    simp only [scoreCross, real_inner_smul_left, integral_const_mul, mul_sum]
  have h₂ : scoreEnergy μ (fun i x => β • a i x) = β ^ 2 * scoreEnergy μ a := by
    simp only [scoreEnergy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul, mul_sum]
  rw [h₁, h₂] at h
  apply (mul_le_mul_iff_right₀ hβ).mp
  exact h.trans_eq (by field_simp)

/-- The bound in (9) given the weak divergence pairing and (8).
`E₀` bounds the entropy drop per particle. -/
theorem particle_energy_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Fin N → Ω → E} {S S₀ divF divEmp : ℝ}
    (hβ : 0 < β) (hσ : β ≤ σN)
    (ha : ∀ i, MemLp (a i) 2 μ) (hb : ∀ i, MemLp (b i) 2 μ)
    (hE : S₀ - S ≤ N * E₀) (hD : -divF ≤ N * t * D)
    (hw : scoreEnergy μ b ≤ N * t * K ^ 2)
    (hibp : -(divEmp / N) = scoreCross μ a b)
    (hdiss : S + σN * scoreEnergy μ a ≤ S₀ - divF - divEmp / N) :
    σN / 2 * scoreEnergy μ a ≤ N * E₀ + N * t * (K ^ 2 / (2 * β) + D) := by
  have h := div_le_div_of_nonneg_right hw (by positivity : 0 ≤ 2 * β)
  rw [mul_div_assoc] at h
  linarith only [hE, hD, hibp, hdiss, h, scoreCross_young hβ ha hb,
    mul_le_mul_of_nonneg_right hσ (scoreEnergy_nonneg μ a)]

/-- A uniform coefficient for (31). The reference score bound is `L` and
the empirical potential has norm at most `d * K`. -/
noncomputable def diffusionConstant (d : ℕ) (β E₀ L D : ℝ) : ℝ :=
  2 * E₀ / β + 2 * L ^ 2 + d ^ 2 / β ^ 2 + 2 * D / β

omit [InnerProductSpace ℝ E] in
theorem uniform_score_budget {d : ℕ} {L M : ℝ} (hN : 0 < N) (ht : 0 ≤ t)
    (hβ : 0 < β) (hσ : β ≤ σN) (hE : 0 ≤ E₀) (hD : 0 ≤ D)
    (hM : diffusionConstant d β E₀ L D ≤ M)
    (hparticle : σN / 2 * scoreEnergy (particleLaw ν ρ t) u ≤
      N * E₀ + N * t * ((d * K) ^ 2 / (2 * β) + D))
    (hreference : scoreEnergy (particleLaw ν ρ t) v ≤ N * t * L ^ 2) :
    (scoreEnergy (particleLaw ν ρ t) u + 2 * scoreEnergy (particleLaw ν ρ t) v) / N ≤
      M * (1 + t * (1 + K ^ 2)) := by
  refine (score_budget_of_energy_bounds hN hβ hσ hparticle hreference).trans ?_
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show 2 * (N * E₀) / (N * β) = 2 * E₀ / β by field_simp]
  unfold diffusionConstant at hM
  have h₁ : 2 * E₀ / β ≤ M := le_trans (by
    linarith only [show 0 ≤ 2 * L ^ 2 + d ^ 2 / β ^ 2 + 2 * D / β by positivity]) hM
  have h₂ : 2 * L ^ 2 + 2 * D / β ≤ M := le_trans (by
    linarith only [show 0 ≤ 2 * E₀ / β + d ^ 2 / β ^ 2 by positivity]) hM
  have h₃ : (d : ℝ) ^ 2 / β ^ 2 ≤ M := le_trans (by
    linarith only [show 0 ≤ 2 * E₀ / β + 2 * L ^ 2 + 2 * D / β by positivity]) hM
  have h := add_le_add h₂ (mul_le_mul_of_nonneg_right h₃ (sq_nonneg K))
  rw [show ((d : ℝ) * K) ^ 2 / β ^ 2 = (d : ℝ) ^ 2 / β ^ 2 * K ^ 2 by ring]
  linarith only [h₁, mul_le_mul_of_nonneg_left h ht]

end JabinWang
