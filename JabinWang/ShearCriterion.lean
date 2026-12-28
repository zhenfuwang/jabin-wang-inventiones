import JabinWang.ShearNonexistence
import JabinWang.Proposition1
import JabinWang.Noninteracting

/-!
# The power shear lies outside the multiplier existence theorem
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {F : Cell (m+1) → E}
  {f : Cell (m+1) → ℝ} {p : State N m → ℝ}

/-- Failure of existence rules out the multiplier and the corresponding
absolute potential without choosing a particular family of dual tests. -/
theorem NoFlow.not_multiplier (hN : 0 < N) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hp : FiniteEntropyDensity (base N m) p)
    (h : NoFlow e F κ p) : ¬ FieldMultiplier F e := by
  intro hb
  have hi := (absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite
  obtain ⟨ρ,w,hs⟩ := proposition1_of_multiplier hN one_pos one_pos le_rfl e hk hd hF hb
    hp.nonneg hp.mass hi
  exact h.no_entropy (f := f) (σ := 1) one_pos hs.initial_law ⟨w,hs.toCompactEntropySolution⟩

theorem profile_not_multiplier (ha : 2 < a) (hd : a < m) {t : ℝ} (ht : 0 < t)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) :
    ¬ FieldMultiplier (field e (profile t a)) e ∧
    ¬ AbsolutePotential (fun x => ‖field e (profile t a) x‖) := by
  let b := (m:ℝ) + 2 - a
  have hb : 0 ≤ b := by unfold b; linarith
  have hd' : b < m := by unfold b; linarith
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have hF := profile_divergence hm hd e.orthonormal t
  have hn := no_flow one_pos hm (by linarith : 0 ≤ a) hb hd'
    (by unfold b; linarith) e (parallel_zero m) (profile_measurable m t a)
    (profile_dominates m ht a)
  have hu := hn.not_multiplier one_pos e NegSobolev.zero DivergenceFreeKernel.zero.div_mem
    hF (initial_finite one_pos hm hb hd').1
  exact ⟨hu,mt (fieldMultiplier_iff e hF).mpr hu⟩

end

end Shear

end JabinWang
