import JabinWang.InviscidIntegralLimit

/-!
# Values of the admissible tests at the endpoints

Pointwise convergence of bounded representatives suffices. The value
at zero is kept separate from the almost-everywhere time statement.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter Finset
open scoped Topology

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {t s C : ℝ}
  {U : ℕ → ℝ → Cell d → ℝ} {p : ℝ → Cell d → ℝ}

structure ValueLimit (U : ℕ → ℝ → Cell d → ℝ) (p : ℝ → Cell d → ℝ) (C t : ℝ) : Prop where
  measurable : ∀ n s, Measurable (U n s)
  bound : ∀ n s, s ∈ Icc 0 t → ∀ x, ‖U n s x‖ ≤ C
  tendsto : ∀ s ∈ Icc 0 t, ∀ x, Tendsto (fun n => U n s x) atTop (𝓝 (p s x))

theorem ValueLimit.observe (h : ValueLimit U p C t) (hs : s ∈ Icc 0 t)
    (hm : (∫ x, ρ s x ∂jointVolume N d) = 1) :
    Tendsto (fun n => observation ρ (U n) s) atTop (𝓝 (observation ρ p s)) := by
  have hi := integrable_of_integral_eq_one hm
  refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ s x‖ * (N * C))
    (fun n => hi.aestronglyMeasurable.mul (Finset.measurable_sum _
      (fun i _ => (h.measurable n s).comp (measurable_pi_apply i))).aestronglyMeasurable)
    (hi.norm.mul_const _) ?_ ?_
  · intro n
    filter_upwards with x
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => h.bound n s hs (x i))
  · filter_upwards with x
    exact tendsto_const_nhds.mul (tendsto_finset_sum univ (fun i _ => h.tendsto s hs (x i)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : Fin d → E}
  {F : Cell d → E} {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {σ τ : ℝ} {P : TestFields d}

theorem Admissible.restrict (h : Admissible ρ w e F f K D σ τ t P) (hs : s ≤ t) :
    Admissible ρ w e F f K D σ τ s P :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h

theorem Admissible.extend (h : ∀ s ∈ Ioo 0 t, Admissible ρ w e F f K D σ τ s P) :
    Admissible ρ w e F f K D σ τ t P :=
  ae_Icc_of_interior h

end JabinWang.Inviscid
