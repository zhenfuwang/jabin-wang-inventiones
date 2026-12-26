import Checks.CosinePotential
import Checks.GibbsTheorem
import Checks.StrictEntropy

/-!
# A strictly positive relative entropy and a nonzero divergence term

For every N greater than one the cosine interaction has a nonuniform
stationary Gibbs law. The entropy estimate has finite right side, and
the ordinary interaction term in (8) is strictly negative at positive
times, exactly compensating the positive Fisher information.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {t σ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cosine_theorem1 (j : Fin d) (hN : 1 < N) (ht : 0 < t)
    (hσ : 0 < σ) (hle : σ ≤ 1) (e : OrthonormalBasis (Fin d) ℝ E) :
    let W := cosinePotential j
    let K := gibbsKernel W
    let D := classicalDivergence K
    let p := fun _ : ℝ => gibbsDensity (N := N) W
    let w := (configurationTest e (p 0)).grad
    let r := fun (_ : ℝ) (_ : Cell d) => (1 : ℝ)
    let H := fun s => particleKL (torusVolume d) (p s) (r s)
    let bound := FirstOrder.extendedUpper p r (functionKernel K) 0 t σ 1 1
    FunctionEntropySolution p w e 0 0 K D 1 t ∧
    (∀ s ∈ Icc 0 t, 0 < H s ∧ H s ≤ bound s ∧ bound s < ∞) ∧
    ∀ s ∈ Ioc 0 t,
      let μ := particleLaw (Measure.pi fun _ => torusVolume d) p s
      let I := scoreEnergy μ (densityScore p w)
      0 < I ∧ functionDivergence μ D = -I ∧ functionDivergence μ D < 0 := by
  intro W K D p w r H bound
  have hn : 0 < N := zero_lt_one.trans hN
  have h := cosine_pair j
  obtain ⟨_, hsol, _, hu⟩ := h.theorem1 hn ht hσ hle e
  have hp := h.density N
  have hx := cosine_nonzero hN (⟨0, hn⟩ : Fin N) j
  have hf : particleKL (torusVolume d) (p 0) (r 0) ≠ ∞ := by
    refine (particleKL_formula hn (ae_of_all _ fun y => (hp.positive y).le) hp.mass
      (ae_of_all _ fun _ => one_pos) (by simp)).1.mpr ?_
    simpa [productDensity] using hp.entropy
  refine ⟨hsol, fun s hs => ⟨hp.strict_kl hx, (hu s hs).1, ?_⟩, fun s hs => ?_⟩
  · dsimp only [bound, FirstOrder.extendedUpper]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
        ⟨hf.lt_top, ENNReal.div_lt_top ENNReal.one_ne_top (by exact_mod_cast hn.ne')⟩,
        ENNReal.ofReal_lt_top⟩)
  · have hi := hp.strict_fisher hx e.orthonormal hs.1
    have hd := (hu s ⟨hs.1.le, hs.2⟩).2
    exact ⟨hi, hd, hd.trans_lt (neg_neg_of_pos hi)⟩

end JabinWang.Checks
