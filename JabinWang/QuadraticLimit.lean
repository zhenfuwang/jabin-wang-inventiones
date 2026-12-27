import JabinWang.QuadraticKL
import JabinWang.ChaoticReference

/-!
# Taking the large population limit in the quadratic estimate
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

/-- Cost of comparing a reference with diffusion τ to one with diffusion σ.
Only the gradient and lower bound of the second density enter. -/
noncomputable def stabilityBound (κ : KernelDistribution d) (τ σ b G t : ℝ)
    (D : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (FirstOrder.quadraticGrowth κ τ b G * t)) *
    (D + ENNReal.ofReal (viscosityRate σ τ (d * (G / b)) * t))

@[simp] theorem stabilityBound_self (κ : KernelDistribution d) (τ b G t : ℝ) :
    stabilityBound κ τ τ b G t 0 = 0 := by
  simp [stabilityBound, viscosityRate]

theorem tendsto_one_div_nat_ennreal :
    Tendsto (fun N : ℕ => 1 / (N : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat
  rw [ENNReal.ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hN), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

/-- No rate of convergence is needed for either of the two initial limits.
The positive particle diffusivities can approach τ from either side. -/
theorem QuadraticEstimate.comparison {D : ℝ≥0∞} (ht : t ∈ Icc 0 T)
    (hτ : 0 < τ) (hν : Tendsto ν atTop (𝓝 τ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (s 0)) atTop (𝓝 D))
    (he : ∀ᶠ N in atTop, QuadraticEstimate (ρ N) (q N) s v κ T σ (ν N) b) :
    ∃ B : ℕ → ℝ≥0∞,
      Tendsto B atTop (𝓝 (stabilityBound κ τ σ b (FirstOrder.size s T) t D)) ∧
      ∀ᶠ N in atTop, particleKL (torusVolume d) (q N t) (v t) ≤ B N := by
  let G := FirstOrder.size s T
  let a := fun x => Real.exp (FirstOrder.quadraticGrowth κ x b G * t)
  let m := fun x => viscosityRate σ x (d * (G / b)) * t
  have ha : ContinuousAt a τ := by
    unfold a FirstOrder.quadraticGrowth FirstOrder.cost interactionConstant
    fun_prop (disch := positivity)
  have hm : ContinuousAt m τ := by
    unfold m viscosityRate
    fun_prop (disch := positivity)
  have hi := (h0.add tendsto_one_div_nat_ennreal).add
    (ENNReal.tendsto_ofReal (hm.tendsto.comp hν))
  rw [add_zero] at hi
  refine ⟨_, ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (ha.tendsto.comp hν))
    (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') hi (Or.inr ENNReal.ofReal_ne_top), ?_⟩
  filter_upwards [he, hν.eventually (lt_mem_nhds hτ)] with N hN hpos
  exact (le_add_of_nonneg_right (zero_le (1 / (N : ℝ≥0∞)))).trans (hN _ hpos le_rfl t ht)

theorem QuadraticEstimate.convergence (ht : t ∈ Icc 0 T)
    (hτ : 0 < τ) (hν : Tendsto ν atTop (𝓝 τ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0))
    (he : ∀ᶠ N in atTop, QuadraticEstimate (ρ N) (q N) r u κ T τ (ν N) c) :
    Tendsto (fun N => particleKL (torusVolume d) (q N t) (u t)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := comparison ht hτ hν h0 he
  rw [stabilityBound_self] at hB
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => zero_le _) hb

end JabinWang
