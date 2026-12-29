import JabinWang.JFA.ParticleODE

/-!
# Uniform time control of empirical test integrals

The velocities can be arbitrarily large. A smooth compactly supported
test bounds the product of speed and differential. The resulting
Lipschitz constant is independent of both initial data and particle count.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : V → V → V} {N : ℕ} {T M : ℝ} {z : ℝ → Fin N → Phase V}
    {φ : Phase V → ℝ}

/-- The same speed bound applies to every trajectory in every system. -/
theorem test_speed (hM : 0 ≤ M) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C ≥ 0, ∀ y : Phase V, ∀ a : V, ‖a‖ ≤ M →
      ‖fderiv ℝ φ y (y.2,a)‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((hc.fderiv ℝ).norm.mul_right
    (f' := fun y => ‖y‖ + M)).exists_bound_of_continuous
      ((hd.continuous_fderiv (by simp)).norm.mul (continuous_id.norm.add continuous_const))
  refine ⟨|C|,abs_nonneg _,fun y a ha => ((fderiv ℝ φ y).le_opNorm _).trans ?_⟩
  have hu : ‖(y.2,a)‖ ≤ ‖y‖ + M := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_le_of_nonneg (norm_snd_le y) hM)
      (le_add_of_nonneg_of_le (norm_nonneg _) ha)
  exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans
    ((le_abs_self _).trans ((hC y).trans (le_abs_self _)))

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem ParticleODE.empirical_lip (h : ParticleODE K z T) (hn : 0 < N)
    (hK : BoundedForce K M) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {C : ℝ} (hu : ∀ y : Phase V, ∀ a : V, ‖a‖ ≤ M → ‖fderiv ℝ φ y (y.2,a)‖ ≤ C)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (∫ y, φ y ∂empiricalLaw (z t)) (∫ y, φ y ∂empiricalLaw (z s)) ≤ C * dist t s := by
  let g (i : Fin N) (r : ℝ) :=
    fderiv ℝ φ (z r i) ((z r i).2,particleDrift Prod.fst K N r (z r) i)
  have hi (i : Fin N) (r : ℝ) (hr : r ∈ Icc 0 T) :
      IntervalIntegrable (g i) volume 0 r ∧
      (∫ w in (0:ℝ)..r, g i w) = φ (z r i) - φ (z 0 i) := by
    obtain ⟨L,hl⟩ := h.lip i
    obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1,
      intervalIntegral.integral_of_le hr.1,← integral_Icc_eq_integral_Ioc]
    refine lipschitz_on_trace
      (hD.comp_lipschitzOnWith (hl.mono (Icc_subset_Icc_right hr.2))) hr.1 ?_
    filter_upwards [restrict_time (h.derivative i) hr] with w hw
    exact (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt w hw
  have hb (i : Fin N) : |φ (z t i) - φ (z s i)| ≤ C * |t-s| := by
    have he := intervalIntegral.integral_interval_sub_left (hi i t ht).1 (hi i s hs).1
    rw [(hi i t ht).2,(hi i s hs).2,sub_sub_sub_cancel_right] at he
    rw [he,← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ =>
      hu _ _ (hK.particleDrift_le Prod.fst hn x (z x) i)
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  rw [empirical_test,empirical_test,Real.dist_eq,Real.dist_eq,← sub_div,
    ← Finset.sum_sub_distrib,abs_div,abs_of_pos hn',div_le_iff₀ hn']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hb i).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]


end
end JabinWang.JFA
