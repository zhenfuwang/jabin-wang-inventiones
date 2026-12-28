import JabinWang.PeriodicBudget

/-!
# Recovering the initial entropy by testing the averaged law
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {C D : ℝ → Axis N d → ℝ} {μ : ℝ → Config N d → ℝ}
  {B ε : ℝ}

/-- The initial observable must be well resolved along with the drift.
No convergence of the averaged densities themselves is assumed. -/
def Resolves (ρ : ℝ → Config N d → ℝ) (b : Axis N d → Config N d → ℝ)
    (σ T : ℝ) (φ : Config N d → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ k, Resolution k b ε ∧ Tested ρ b σ T k ∧
    ∀ x y, k (x-y) ≠ 0 → |φ x - φ y| ≤ ε

theorem Equation.resolves (h : Equation ρ b σ T) (hf : JointPeriodicTest φ) :
    Resolves ρ b σ T φ := by
  intro ε hε
  obtain ⟨n,hk,hn⟩ := ((bump_resolution h.smooth hε).and (close_of_bump hf hε)).exists
  exact ⟨_,hk,fun x => h.balance _ (hk.test.reflect x),hn⟩

theorem drift_bound (hb : ∀ a, JointPeriodicTest (b a)) : ∃ B, ∀ a x, |b a x| ≤ B := by
  choose L hL using fun a => (hb a).2.2
  exact ⟨∑ a, |L a|,fun a x => (hL a x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |L i|) (fun i _ => abs_nonneg _) (Finset.mem_univ a)))⟩

theorem Averaging.initial_lower (hk : Averaging k) (hf : JointPeriodicTest φ)
    (hp : ∀ x, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1) (hε : 0 < ε)
    (hn : ∀ x y, k (x-y) ≠ 0 → |φ x - φ y| ≤ ε) :
    entropyTest (base N d) p (fun _ => 1) φ ≤
      entropyIntegral (fun x => convolve k p x + ε^2) + ε - ε^2 * ∫ x, φ x ∂base N d := by
  have hu := convolve_test hk.test (integrable_of_integral_eq_one hm)
  have hv := hu.add (JointPeriodicTest.const (ε^2))
  have hpos (x) : 0 < convolve k p x + ε^2 :=
    add_pos_of_nonneg_of_pos (convolve_nonneg hk.positive hp x) (pow_pos hε 2)
  have he : JointPeriodicTest (fun x => Real.exp (φ x)) :=
    joint_of_periodic hf.1.exp fun a x => congrArg Real.exp (hf.2.1 a x)
  have hi := (hu.mul hf).integral
  have hj := hf.integral.const_mul (ε^2)
  have ha := (integrable_const (μ := base N d) (1:ℝ)).sub' he.integral
  have hd : Integrable (fun x => convolve k p x * φ x + ε^2 * φ x) (base N d) := hi.add hj
  have hs := integral_mono (hd.add ha) (entropy_test hv hpos).integral (fun x => by
    simpa only [add_mul] using entropy_support (hpos x).le (φ x))
  simp only [Pi.add_apply] at hs
  rw [integral_add hd ha,integral_add hi hj,integral_const_mul,
    integral_sub (integrable_const 1) he.integral] at hs
  rw [show (∫ _x, (1:ℝ) ∂base N d) = 1 by simp] at hs
  simp only [entropyTest,one_mul,entropyIntegral]
  linarith only [hs,(abs_le.mp (hk.expectation hf hn hp hm)).1]

/-- Reverse entropy inequality for every initial observable retained
by the averaging kernels on which the law satisfies the weak equation. -/
theorem Budget.reverse_test (h : Budget ρ C T) (ht : 0 ≤ T)
    (hb : ∀ a, JointPeriodicTest (b a)) (hσ : 0 ≤ σ) (hf : JointPeriodicTest φ)
    (hr : Resolves ρ b σ T φ) :
    entropyTest (base N d) (ρ 0) (fun _ => 1) φ ≤ production ρ b σ T C := by
  obtain ⟨B,hB⟩ := drift_bound hb
  let f (ε : ℝ) := production ρ b σ T C + ε * (∫ s in (0:ℝ)..T, loss B C s) +
    (ε^2)^2 + ε - ε^2 * ∫ x, φ x ∂base N d
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 0 = production ρ b σ T C := by simp [f]
  rw [← he]
  have hl : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
  obtain ⟨k,hk,heq,hn⟩ := hr ε hε
  have h₀ := left_mem_Icc.mpr ht
  refine (hk.toAveraging.initial_lower hf (h.nonneg 0 h₀) (h.mass 0 h₀) hε hn).trans ?_
  unfold f
  linarith only [h.regularized ht hb hB hε hσ hk heq]

/-- Testing only a family of averaging kernels that resolves the drift
already bounds production below by the entropy of the uniform law. -/
theorem Budget.reverse_zero (h : Budget ρ C T) (ht : 0 ≤ T)
    (hb : ∀ a, JointPeriodicTest (b a)) (hσ : 0 ≤ σ)
    (hr : ∀ ε > (0:ℝ), ∃ k, Resolution k b ε ∧ Tested ρ b σ T k) :
    0 ≤ production ρ b σ T C := by
  have hz : Resolves ρ b σ T (fun _ => 0) := by
    intro ε hε
    obtain ⟨k,hk,he⟩ := hr ε hε
    exact ⟨k,hk,he,fun _ _ _ => by simpa using hε.le⟩
  simpa [entropyTest] using h.reverse_test ht hb hσ (JointPeriodicTest.const 0) hz

theorem entropy_bound (hp : ∀ x, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (hmp : Measurable p) (hr : ∀ φ, JointPeriodicTest φ →
      entropyTest (base N d) p (fun _ => 1) φ ≤ r) :
    Integrable (fun x => p x * Real.log (p x)) (base N d) ∧ entropyIntegral p ≤ r := by
  have hu := entropy_of_periodic_test_bound hp (fun _ => zero_lt_one) hm
    (show (∫ _x, (1:ℝ) ∂base N d) = 1 by simp) hmp measurable_const hr
  simp only [div_one] at hu
  exact ⟨hu.1,(entropyIntegral_eq hm hu.1).trans_le hu.2⟩

/-- With the full weak equation, finite Fisher cost and finite terminal
entropy force finite initial entropy, as well as the reverse inequality. -/
theorem Budget.reverse (h : Budget ρ C T) (ht : 0 ≤ T)
    (he : Equation ρ b σ T) (hσ : 0 ≤ σ) :
    Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) (base N d) ∧
      entropyIntegral (ρ 0) ≤ production ρ b σ T C :=
  entropy_bound (h.nonneg 0 (left_mem_Icc.mpr ht)) (h.mass 0 (left_mem_Icc.mpr ht))
    (h.measurable 0 (left_mem_Icc.mpr ht))
    (fun _ hf => h.reverse_test ht he.smooth hσ hf (he.resolves hf))

end PeriodicFlow

end JabinWang
