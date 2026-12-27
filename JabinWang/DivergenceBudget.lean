import JabinWang.DisplacementBound
import JabinWang.RowDisplacements
import JabinWang.KernelDrift
import JabinWang.ReferenceRatios

/-!
# The divergence term in Proposition 1

Estimate one displacement at a time by the norm of div K alone.
There are N - 1 such terms in each row, normalized by N. The
potential representing K does not enter the bound.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E]
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsFiniteMeasure μ]
  {κ : KernelDistribution d} {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}

theorem erased_mean_abs_le {i : Fin N} {a : Fin N → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (ha : ∀ l, i ≠ l → |a l| ≤ B) :
    |(∑ l ∈ univ.erase i, a l) / N| ≤ B := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l hl =>
    ha l (mem_erase.mp hl).1.symm).trans ?_)
  have hcard : (univ.erase i).card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
  rw [sum_const, nsmul_eq_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hb

theorem divergence_row_le [InnerProductSpace ℝ E] (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : RelativeAC μ)
    (i : Fin N) (hu : MemLp (u i) 2 μ)
    (hr : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j (fun _ => 1)
      (fun z => ⟪u i z, e j⟫)) :
    |particleAction μ (kernelDiv κ) () i (fun _ => 1)| ≤
      frobeniusNegativeNorm (kernelDiv κ) * ∫ z, ‖u i z‖ ∂μ := by
  have hi := hu.integrable (by norm_num)
  have hH := fun j => hi.inner_const (𝕜 := ℝ) (e j)
  obtain ⟨P, G, h⟩ := ha.displacements i (integrable_const 1) hH hr
  rw [h.divergence ha (integrable_const _) hH hr (kernelSplit_chosen hk hd)]
  refine erased_mean_abs_le (mul_nonneg (frobeniusNegativeNorm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)) fun l hl => ?_
  exact (h l hl).scalar_bound hd hi.norm
    (ae_of_all _ fun z => ⟨norm_nonneg _, vector_projection_le he (u i z)⟩)

theorem integrated_norm_young {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    [IsFiniteMeasure m] {a : Ω → E} {β : ℝ} (ha : MemLp a 2 m) (hβ : 0 < β) (B : ℝ) :
    B * (∫ z, ‖a z‖ ∂m) ≤ β / 2 * (∫ z, ‖a z‖ ^ 2 ∂m) + m.real Set.univ * (B ^ 2 / (2 * β)) := by
  have hi := ha.integrable_norm_pow (p := 2) (by decide)
  have hc := integrable_const (μ := m) (B ^ 2 / (2 * β))
  have he := integral_mono (((ha.integrable (by norm_num)).norm).const_mul B)
    ((hi.const_mul (β / 2)).add hc) (by
      intro z
      change B * ‖a z‖ ≤ β / 2 * ‖a z‖ ^ 2 + B ^ 2 / (2 * β)
      field_simp
      nlinarith only [sq_nonneg (B - β * ‖a z‖)])
  simp only [Pi.add_apply] at he
  rw [integral_add (hi.const_mul _) hc, integral_const_mul, integral_const_mul, integral_const,
    smul_eq_mul] at he
  exact he

theorem kernelParticleDivergence_budget [InnerProductSpace ℝ E] {β : ℝ} (hβ : 0 < β)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (ha : RelativeAC μ) (hu : ∀ i, MemLp (u i) 2 μ)
    (hr : ∀ i l, i ≠ l → ∀ j, RelativeCoordinate μ i l j (fun _ => 1)
      (fun z => ⟪u i z, e j⟫)) :
    |kernelParticleDivergence μ κ| ≤ β / 2 * scoreEnergy μ u +
      N * μ.real Set.univ * (frobeniusNegativeNorm (kernelDiv κ) ^ 2 / (2 * β)) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (divergence_row_le he hk hd ha i (hu i) (hr i)).trans
      (integrated_norm_young (hu i) hβ _)).trans_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc (N : ℝ)]
  rfl

end JabinWang
