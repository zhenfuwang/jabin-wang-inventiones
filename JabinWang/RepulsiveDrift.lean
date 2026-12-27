import JabinWang.RepulsiveBalance

/-!
# Bounds on the mean force under the evolving particle law
-/

namespace JabinWang

open MeasureTheory Set InteractionFields
open scoped RealInnerProductSpace ENNReal ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B T s σ : ℝ} {U : (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

variable {r a L V : ℝ} {p : (Fin N → Cell d) → ℝ}

namespace RepulsivePotential

open Real

variable (h : RepulsivePotential κ K U B r a L V)
  (he : Orthonormal ℝ e) (hσ : 0 < σ)
  (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 κ σ σ T)

/-- This exponent absorbs the possible decrease in expected squared
force away from the uniform product. -/
noncomputable def exponent (σ r a L V : ℝ) : ℝ := σ*r + (2*L^2*V/a)/σ

noncomputable def gain (σ r a L V s : ℝ) : ℝ :=
  let b := exponent σ r a L V
  a/(2*b) * (1 - exp (-(b*s)))

include h hσ in
theorem exponent_pos : 0 < exponent σ r a L V := by
  have hr := h.rate
  have ha := h.strength
  have hv := h.moment
  unfold exponent
  positivity

include h hσ in
theorem gain_pos (hs : 0 < s) : 0 < gain σ r a L V s := by
  have hb := h.exponent_pos hσ
  exact mul_pos (div_pos h.strength (by positivity))
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hb hs))))

include hp in
theorem finite (hs : s ∈ Icc 0 T) : FiniteEntropyDensity (base N d) (ρ s) :=
  ⟨ae_of_all _ (hp.nonneg s), hp.mass s hs, (hp.nine s hs).1.entropy⟩

include h he hσ hp

theorem mean_nonneg (hs : s ∈ Icc 0 T) : 0 ≤ mean (ρ s) U := by
  obtain ⟨hh,hm⟩ := hp.uniform_energy h.toReversibleInteraction he hσ hs h.centered
  exact (mul_nonneg hσ.le hh).trans hm

theorem speed_upper (hs : s ∈ Icc 0 T) : speed ρ U σ r 0 s ≤ L := by
  have hm := h.mean_nonneg he hσ hp hs
  have hx := h.force_upper (finite hp hs)
  simp only [speed, zero_mul, exp_zero, one_mul, zero_sub]
  linarith only [hx, mul_nonneg (mul_pos hσ h.rate).le hm, mul_nonneg h.bound.le hm]

theorem mean_upper (hs : s ∈ Icc 0 T) : mean (ρ s) U ≤ L * s := by
  obtain ⟨hi,hb⟩ := h.balance he hp hs 0
  have hu := intervalIntegral.integral_mono_on hs.1 hi (intervalIntegrable_const (c := L))
    fun t ht => h.speed_upper he hσ hp (Icc_subset_Icc_right hs.2 ht)
  rw [hb, zero_mul, exp_zero, mul_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_comm s] at hu
  exact hu

theorem speed_lower (hs : s ∈ Icc 0 T) :
    exp (exponent σ r a L V * s) * (a/2) ≤ speed ρ U σ r (exponent σ r a L V) s := by
  have hh := (hp.uniform_energy h.toReversibleInteraction he hσ hs h.centered).2
  have hx := h.force_lower (finite hp hs)
  have ha := h.strength
  have hv := h.moment
  have hc := mul_le_mul_of_nonneg_left ((le_div_iff₀' hσ).mpr hh)
    (by positivity : 0 ≤ 2 * L^2 * V / a)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [exponent, add_sub_cancel_left, div_mul_eq_mul_div, mul_div_assoc]
  unfold mean at *
  linarith only [hc,hx]

theorem mean_lower (hs : s ∈ Icc 0 T) : gain σ r a L V s ≤ mean (ρ s) U := by
  let b := exponent σ r a L V
  have hb : 0 < b := h.exponent_pos hσ
  obtain ⟨hi,hq⟩ := h.balance he hp hs b
  have ht : Continuous (fun t : ℝ => exp (b*t) * (a/2)) := by fun_prop
  have hu := intervalIntegral.integral_mono_on hs.1 (ht.intervalIntegrable 0 s) hi
    fun t hn => h.speed_lower he hσ hp (Icc_subset_Icc_right hs.2 hn)
  have hd (t : ℝ) : HasDerivAt (fun q => exp (b*q) * (a/(2*b)))
      (exp (b*t) * (a/2)) t := by
    convert ((((hasDerivAt_id' t).const_mul b).exp).mul_const (a/(2*b))) using 1
    field_simp
  rw [hq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (ht.intervalIntegrable _ _), mul_zero, exp_zero, one_mul] at hu
  apply (mul_le_mul_iff_left₀ (exp_pos (b*s))).mp
  change a/(2*b) * (1 - exp (-(b*s))) * exp (b*s) ≤ _
  rw [mul_assoc, sub_mul, ← exp_add, neg_add_cancel, exp_zero, one_mul, mul_sub, mul_one,
    mul_comm _ (exp (b*s))]
  exact hu

end RepulsivePotential

end JabinWang
