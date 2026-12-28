import JabinWang.GreenPoissonBounds

/-!
# Pointwise Poisson inequalities stable under bounded transport
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

def lower (σ B : ℝ) (u : Cell m → ℝ) (y : Cell m) :=
  σ * (-lap u y) - B * slope u y

def upper (σ B : ℝ) (u : Cell m → ℝ) (y : Cell m) :=
  σ * |lap u y| + B * (slope u y + u y)

def intensity (σ : ℝ) := σ * k^2

theorem intensity_pos (hσ : 0 < σ) : 0 < intensity σ :=
  mul_pos hσ (sq_pos_of_pos k_pos)

theorem auxiliary_test (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) :
    let s := poleOrder m
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ y : Cell m,
      intensity σ / 4 * barrier δ (s+3/4) y ≤
        lower σ B (potential δ (s-1/4)) y + C := by
  intro s
  have hu := (LowerOrder.power m (by linarith : s-1/4 < s+3/4)).scale (intensity_pos hσ).le
  have hv := (LowerOrder.slope_le m (by linarith : s-1/4+1/2 < s+3/4)).scale hB
  obtain ⟨C,hC,he⟩ := (hu.add hv) (intensity σ / 4) (by have := intensity_pos hσ; positivity)
  refine ⟨C,hC,fun δ hδ y => ?_⟩
  have hl := mul_le_mul_of_nonneg_left (lap_auxiliary hm hδ.1 y) hσ.le
  have hh := he δ hδ y
  unfold lower intensity s at *
  linarith only [hl,hh]

/-- The absolute error of both transport inequalities has a uniformly
small coefficient in the stronger auxiliary moment. -/
theorem main_test (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hε : 0 < ε) :
    let s := poleOrder m
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ y : Cell m,
      intensity σ * charge δ s y ≤ lower σ B (potential δ s) y +
        (C + ε * barrier δ (s+3/4) y) ∧
      upper σ B (potential δ s) y ≤ intensity σ * charge δ s y +
        (C + ε * barrier δ (s+3/4) y) := by
  intro s
  have hs : 0 ≤ s := pole_nonneg hm
  have ha : s < s + 3/4 := by linarith
  have hb := LowerOrder.power m ha
  have hi := intensity_pos hσ
  have hf := (hb.scale (show 0 ≤ intensity σ * (s+1) by positivity))
  have hg := ((LowerOrder.slope_le m (by linarith : s+1/2 < s+3/4)).add
    (LowerOrder.potential_le m ha)).scale hB
  obtain ⟨C,hC,he⟩ := (hf.add hg) ε hε
  refine ⟨C,hC,fun δ hδ y => ?_⟩
  obtain ⟨hl,hu⟩ := lap_charge hm hδ.1 y
  have hl' := mul_le_mul_of_nonneg_left hl hσ.le
  have hu' := mul_le_mul_of_nonneg_left hu hσ.le
  have hh := he δ hδ y
  have hh' := mul_nonneg (mul_nonneg hi.le hs) (barrier_pos hδ.1 s y).le
  have hn := mul_nonneg hB (potential_nonneg hδ s y)
  unfold lower upper intensity s at *
  constructor
  · linarith only [hl',hh,hh',hn]
  linarith only [hu',hh]

end Shear.Green

end

end JabinWang
