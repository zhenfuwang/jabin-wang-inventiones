import JabinWang.DivergenceFluctuation
import JabinWang.CellShift
import JabinWang.EntropyBudget
import JabinWang.FisherTime

/-!
# Total empirical energy of a centered vector potential
-/

namespace JabinWang
namespace DivergenceEstimate

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {κ : KernelDistribution d}
  {U : Fin d → Cell d → ℝ} {B : ℝ}

open Finset InteractionFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {W : Fin d → Fin d → Cell d → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {σ T t : ℝ}

local notation "ν" => Measure.pi (fun _ : Fin N => torusVolume d)

/-- The sum of the squared norms for all particles has a bound with
no explicit factor of N. The input law can be correlated. -/
theorem single (h : KernelSplit κ W U B) (he : Orthonormal ℝ e) (hB : 0 ≤ B)
    {p : (Fin N → Cell d) → ℝ} (hp : FiniteEntropyDensity ν p) (i : Fin N) (t : ℝ) :
    (∫ x, p x * ‖empiricalPotential e (kernelFields 0 U 0 0) i (t,x)‖ ^ 2 ∂ν) ≤
      d * ((2 * B)^2 / N * (logPairing ν p p + 1 / 2)) := by
  let V := fun j x y => U j (x - y)
  have hm (j) : Measurable (Function.uncurry (V j)) :=
    (h.vector_meas j).comp (measurable_fst.sub measurable_snd)
  have hb (j x y) : |V j x y| ≤ B := h.vector_bound j _
  have hc (j x) : ∫ y, V j x y ∂torusVolume d = 0 :=
    (integral_cell_sub (h.vector_per j) x).trans (h.mean_zero j)
  have heq (x : Fin N → Cell d) :
      ‖empiricalPotential e (kernelFields 0 U 0 0) i (t,x)‖ ^ 2 =
        ∑ j, empiricalRowMean (V j) i x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [RCLike.conj_to_real, sq] using he.inner_sum
      (fun j => empiricalRowMean (V j) i x) (fun j => empiricalRowMean (V j) i x) univ
  simp_rw [heq, mul_sum]
  rw [integral_finset_sum _ fun j _ =>
    ((observable (hm j) (hb j) i).pow 2).weighted hp.integrable]
  refine (sum_le_sum fun j _ => row_bound hp (hm j) hB (hb j) (hc j) i).trans_eq ?_
  simp

theorem spatial (hN : 0 < N) (h : KernelSplit κ W U B) (he : Orthonormal ℝ e) (hB : 0 ≤ B)
    (hp : FiniteEntropyDensity ν (ρ t)) :
    N * spatialFisher ν ρ (empiricalPotential e (kernelFields 0 U 0 0)) t ≤
      (d * (2 * B)^2) * (logPairing ν (ρ t) (ρ t) + 1 / 2) := by
  have hn := (Nat.cast_pos.mpr hN : (0:ℝ) < N).ne'
  rw [spatialFisher, mul_div_cancel₀ _ hn]
  refine (sum_le_sum fun i _ => single h he hB hp i t).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end

end DivergenceEstimate

end JabinWang
