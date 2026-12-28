import JabinWang.GreenTransport

/-!
# The initial potential and two moments of the occupation law
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

def start (ν : Measure (Cell m)) (δ : ℝ) (c : Cell m) :=
  ∫ y, potential δ (poleOrder m) (y+c) ∂ν

def bulk (μ : Measure (Cell m)) (δ : ℝ) (c : Cell m) :=
  ∫ y, barrier δ (poleOrder m + 3/4) (y+c) ∂μ

def probe (μ : Measure (Cell m)) (δ : ℝ) (c : Cell m) :=
  ∫ y, charge δ (poleOrder m) (y+c) ∂μ

theorem start_nonneg (ν : Measure (Cell m)) (hδ : δ ∈ Ioc (0:ℝ) 1) (c : Cell m) :
    0 ≤ start ν δ c := integral_nonneg fun _ => potential_nonneg hδ _ _

theorem bulk_nonneg (μ : Measure (Cell m)) (hδ : 0 < δ) (c : Cell m) :
    0 ≤ bulk μ δ c := integral_nonneg fun _ => (barrier_pos hδ _ _).le

theorem probe_nonneg (hm : 1 < m) (μ : Measure (Cell m)) (hδ : 0 < δ) (c : Cell m) :
    0 ≤ probe μ δ c := integral_nonneg fun _ => charge_nonneg hδ (pole_nonneg hm) _

/-- This estimate is independent of the two measures apart from
normalization and the mass bound in the transport inequalities. -/
theorem bulk_estimate (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ν μ : Measure (Cell m)) [IsProbabilityMeasure ν] [IsFiniteMeasure μ],
      Transport ν μ σ B T → ∀ δ ∈ Ioc (0:ℝ) 1, ∀ c : Cell m,
        bulk μ δ c ≤ M * (1 + start ν δ c) := by
  let s := poleOrder m
  have hs : 0 ≤ s := pole_nonneg hm
  obtain ⟨C,hC,ha⟩ := auxiliary_test hm hσ hB
  obtain ⟨D,hD,hd⟩ := potential_compare m (by linarith : s-1/4 < s)
  have hi := intensity_pos hσ
  let M := (D + C*T + s) / (intensity σ / 4)
  refine ⟨M,by unfold M; positivity,?_⟩
  intro ν μ _ _ h δ hδ c
  have hu := potential_test m hδ.1 (s-1/4)
  have hv := potential_test m hδ.1 s
  have hx := (h.shift hu (potential_nonneg hδ _) c).1
  have hb := integral_mono ((test_integrable μ ((barrier_test m hδ.1 (s+3/4)).shift c)).const_mul
    (intensity σ/4)) ((lower_integrable μ σ B hu c).add (integrable_const C))
    (fun y => ha δ hδ (y+c))
  rw [integral_const_mul,integral_add' (lower_integrable μ σ B hu c) (integrable_const C),
    integral_const,smul_eq_mul] at hb
  have he := integral_mono (test_integrable ν (hu.shift c))
    ((integrable_const D).add ((test_integrable ν (hv.shift c)).const_mul s))
    (fun y => hd δ hδ (y+c))
  rw [integral_add' (integrable_const D) ((test_integrable ν (hv.shift c)).const_mul s),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at he
  have hj := hb.trans (add_le_add (hx.trans he) (mul_le_mul_of_nonneg_right h.mass hC))
  change intensity σ/4 * bulk μ δ c ≤ D + s * start ν δ c + T * C at hj
  unfold M
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < intensity σ / 4),mul_comm]
  refine hj.trans ?_
  have hn := start_nonneg ν hδ c
  nlinarith only [mul_nonneg (add_nonneg hD (mul_nonneg hC hT)) hn,hs]

end Shear.Green

end

end JabinWang
