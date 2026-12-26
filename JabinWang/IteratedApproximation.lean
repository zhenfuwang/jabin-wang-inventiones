import JabinWang.RestrictedLogTests

/-!
# Two successive approximations of a weak test

A Steklov average is taken before ordinary smooth convolution. At each
endpoint the countable family of smooth tests contains a diagonal sequence
converging simultaneously for the two traces and all particle derivatives.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
  {μ : Measure Ω} {p : ℝ≥0∞} {g : ℕ → ℕ → Ω → V} {f : Ω → V}

def IteratedApproximation (μ : Measure Ω) (p : ℝ≥0∞) (g : ℕ → ℕ → Ω → V)
    (f : Ω → V) : Prop :=
  ∃ a, LpApproximation μ p a f ∧ ∀ n, LpApproximation μ p (g n) (a n)

namespace IteratedApproximation

noncomputable def radius (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))

def close (h : IteratedApproximation μ p g f) (n m : ℕ) : Prop :=
  eLpNorm (g n m - h.choose n) p μ ≤ radius n

theorem eventually_close (h : IteratedApproximation μ p g f) (n : ℕ) :
    ∀ᶠ m in atTop, h.close n m :=
  (h.choose_spec.2 n).converges.eventually (ge_mem_nhds (by unfold radius; positivity))

theorem diagonal (h : IteratedApproximation μ p g f) (hp : 1 ≤ p) {j : ℕ → ℕ}
    (hj : ∀ n, h.close n (j n)) : LpApproximation μ p (fun n => g n (j n)) f := by
  obtain ⟨ha, hg⟩ := h.choose_spec
  refine ⟨fun n => (hg n).terms _, ha.limit, ?_⟩
  have hr : Tendsto radius atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := hr.add ha.converges
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => ?_)
  have he := eLpNorm_add_le (((hg n).terms (j n)).sub (ha.terms n)).1
    ((ha.terms n).sub ha.limit).1 hp
  rw [sub_add_sub_cancel] at he
  exact he.trans (add_le_add (hj n) le_rfl)

theorem congr_limit {f' : Ω → V} (h : IteratedApproximation μ p g f) (he : f =ᵐ[μ] f') :
    IteratedApproximation μ p g f' :=
  ⟨_, h.choose_spec.1.congr_limit he, h.choose_spec.2⟩

theorem add {g' : ℕ → ℕ → Ω → V} {f' : Ω → V}
    (h : IteratedApproximation μ p g f) (h' : IteratedApproximation μ p g' f') (hp : 1 ≤ p) :
    IteratedApproximation μ p (fun n m => g n m + g' n m) (f + f') :=
  ⟨_, h.choose_spec.1.add hp h'.choose_spec.1,
    fun n => (h.choose_spec.2 n).add hp (h'.choose_spec.2 n)⟩

end IteratedApproximation
end JabinWang
