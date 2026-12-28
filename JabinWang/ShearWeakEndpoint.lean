import JabinWang.ShearFormThreshold
import JabinWang.ShearWeakThreshold

/-!
# Endpoint examples and equivalences for universal shear solvability
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {θ : ℝ} {c : Cell m}

theorem power_mem_iff (hm : 0 < m) {q : ℝ} (hq : 0 < q) :
    MemLp (power a) (ENNReal.ofReal q) (torusVolume m) ↔ a * q < m := by
  rw [← integrable_norm_rpow_iff (power_measurable m a).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hq.le]
  have he : (fun x : Cell m => ‖power a x‖ ^ q) = power (a * q) := by
    funext x
    rw [Real.norm_of_nonneg (power_nonneg _ _),power,power,← Real.rpow_mul (radius_nonneg _),
      neg_mul]
  rw [he,power_integrable_iff hm]

theorem power_endpoint (hm : 0 < m) (ha : 0 < a) :
    WeakTail (torusVolume m) ((m:ℝ)/a) (power a) (2 ^ a) ∧
    ¬ MemLp (power a) (ENNReal.ofReal ((m:ℝ)/a)) (torusVolume m) := by
  refine ⟨power_weak hm ha,?_⟩
  rw [power_mem_iff hm (by positivity),mul_div_cancel₀ _ ha.ne']
  exact lt_irrefl _

/-- Within the comparable-power class the quadratic bound characterizes
solvability for all initial laws. The proof of the analytic bound does
not use the existence theorem. -/
theorem form_iff_universal (hm : 0 < m) (hN : 0 < N) (hT : 0 < T)
    (hθ : 0 < θ) (hle : θ ≤ σ) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e)
    (hu : Controlled g a) (hl : Dominates g a) (hb : a < m) :
    FormMultiplier g ↔ ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
      ∃ ρ w, Solution p ρ w e g κ θ σ T := by
  refine ⟨fun h _ hp => form_solution hN hT hθ hle e hk hd ha hF hp h,fun h => ?_⟩
  apply (form_iff hm (speed_of_divergence e hF).measurable hu hl).mpr
  refine ⟨hb,?_⟩
  rcases le_or_gt m 2 with he|he
  · exact hb.le.trans (by exact_mod_cast he)
  exact (universal_iff he hN hT hθ hle e hk hd ha hF hu hl hb).1.mp h

end

end Shear

end JabinWang
