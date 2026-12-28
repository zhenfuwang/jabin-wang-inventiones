import JabinWang.GreenMoments

/-!
# Two estimates on a regularized charge with the same lower order error
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

/-- The error is a finite constant and an arbitrarily small multiple
of the moment handled by the auxiliary test. -/
theorem charge_error (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ν μ : Measure (Cell m)) [IsFiniteMeasure μ],
      Transport ν μ σ B T → ∀ δ ∈ Ioc (0:ℝ) 1, ∀ c : Cell m,
        intensity σ * probe μ δ c ≤ start ν δ c + (D + ε * bulk μ δ c) ∧
        start ν δ c ≤ intensity σ * probe μ δ c + (D + ε * bulk μ δ c) := by
  let s := poleOrder m
  obtain ⟨C,hC,he⟩ := main_test hm hσ hB hε
  refine ⟨C*T,mul_nonneg hC hT,?_⟩
  intro ν μ _ h δ hδ c
  have hu := potential_test m hδ.1 s
  have hx := h.shift hu (potential_nonneg hδ _) c
  let f := fun y => intensity σ * charge δ s (y+c)
  let g := fun y => C + ε * barrier δ (s+3/4) (y+c)
  have hf : Integrable f μ :=
    (test_integrable μ ((charge_test m hδ.1 s).shift c)).const_mul _
  have ha := (test_integrable μ ((barrier_test m hδ.1 (s+3/4)).shift c)).const_mul ε
  have hg : Integrable g μ := (integrable_const C).add ha
  have hl := integral_mono hf ((lower_integrable μ σ B hu c).add hg)
    (fun y => (he δ hδ (y+c)).1)
  have hr := integral_mono (upper_integrable μ σ B hu c) (hf.add hg)
    (fun y => (he δ hδ (y+c)).2)
  have hq : (∫ y, f y ∂μ) = intensity σ * probe μ δ c := integral_const_mul _ _
  have hb : (∫ y, g y ∂μ) ≤ C*T + ε * bulk μ δ c := by
    unfold g
    rw [integral_add (integrable_const C) ha,integral_const_mul,integral_const,smul_eq_mul,
      mul_comm _ C]
    exact add_le_add (mul_le_mul_of_nonneg_left h.mass hC) le_rfl
  rw [hq,integral_add' (lower_integrable μ σ B hu c) hg] at hl
  rw [integral_add' hf hg,hq] at hr
  exact ⟨hl.trans (add_le_add hx.1 hb),hx.2.trans (hr.trans (add_le_add le_rfl hb))⟩

end Shear.Green

end

end JabinWang
