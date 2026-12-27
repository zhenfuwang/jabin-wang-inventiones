import JabinWang.InviscidRate

/-!
# Closure of the empirical test inequality

The value, heat operator and spatial gradient can converge separately.
Only the observed values and the integrated rate enter the passage
to the limit. A countable intersection suffices for all endpoints of
a sequence of tests.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {φ : ℝ × Cell d → ℝ} {σ τ t L : ℝ}

structure TestFields (d : ℕ) where
  value : ℝ → Cell d → ℝ
  heat : ℝ × Cell d → ℝ
  grad : ℝ → Fin d → Cell d → ℝ

noncomputable def smoothFields (σ : ℝ) (φ : ℝ × Cell d → ℝ) : TestFields d :=
  ⟨Function.curry φ, heatOperator σ φ, testGradient φ⟩

noncomputable def referenceFields (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ)
    (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (σ : ℝ) (r : ℝ → Cell d → ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) : TestFields d :=
  ⟨logarithm r, logSource e F f K D σ r g, g⟩

def Admissible (ρ : ℝ → (Fin N → Cell d) → ℝ) (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (σ τ t : ℝ) (P : TestFields d) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t),
    let ν := particleLaw (jointVolume N d) ρ s
    Integrable (evaluatedRate e F f K D σ τ P.heat P.grad) ν ∧
    (∫ z, evaluatedRate e F f K D σ τ P.heat P.grad z ∂ν) ≤
      observation ρ P.value s - observation ρ P.value 0 +
      (∫ z, totalDiv f D z ∂ν) + τ * (totalFisher ρ w s).toReal

theorem EmpiricalSolution.smooth (h : EmpiricalSolution ρ w e F f K D τ t)
    (hτ : 0 ≤ τ) (hσ : τ = 0 → σ = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hm : Measurable D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) (hφ : Test φ) :
    Admissible ρ w e F f K D σ τ t (smoothFields σ φ) := by
  have heq : dualTest e F f K D σ τ φ (N := N) =
      evaluatedRate e F f K D σ τ (heatOperator σ φ) (testGradient φ) :=
    funext (dualTest_eq _ _ _ _ _ _ _ _)
  have hi := h.test hτ hσ h0 he hF hm hb hz hφ
  rw [heq] at hi
  exact hi

namespace Admissible

theorem limit {P : TestFields d} {Q : ℕ → TestFields d}
    (ha : ∀ n, Admissible ρ w e F f K D σ τ t (Q n))
    (h0 : Tendsto (fun n => observation ρ (Q n).value 0) atTop (𝓝 (observation ρ P.value 0)))
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Tendsto (fun n => observation ρ (Q n).value s) atTop (𝓝 (observation ρ P.value s)))
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      let ν := particleLaw (jointVolume N d) ρ s
      Integrable (evaluatedRate e F f K D σ τ P.heat P.grad) ν ∧
      Tendsto (fun n => ∫ z, evaluatedRate e F f K D σ τ (Q n).heat (Q n).grad z ∂ν)
        atTop (𝓝 (∫ z, evaluatedRate e F f K D σ τ P.heat P.grad z ∂ν))) :
    Admissible ρ w e F f K D σ τ t P := by
  filter_upwards [ae_all_iff.mpr ha, hs, hi] with s hu hv hw
  exact ⟨hw.1, le_of_tendsto_of_tendsto hw.2 (((hv.sub h0).add_const _).add_const _)
    (Eventually.of_forall fun n => (hu n).2)⟩

theorem congr {P Q : TestFields d} (ha : Admissible ρ w e F f K D σ τ t P)
    (h0 : observation ρ P.value 0 = observation ρ Q.value 0)
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 t), observation ρ P.value s = observation ρ Q.value s)
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      evaluatedRate e F f K D σ τ P.heat P.grad =ᵐ[particleLaw (jointVolume N d) ρ s]
        evaluatedRate e F f K D σ τ Q.heat Q.grad) :
    Admissible ρ w e F f K D σ τ t Q := by
  filter_upwards [ha, hs, hi] with s hu hv hw
  refine ⟨hu.1.congr hw, ?_⟩
  rw [← integral_congr_ae hw, ← h0, ← hv]
  exact hu.2

end Admissible
end JabinWang.Inviscid
