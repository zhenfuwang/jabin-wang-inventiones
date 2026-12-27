import Checks.CornerEquation
import Checks.ViscosityTime
import JabinWang.InviscidRawTraces
import JabinWang.Theorem2Closed

/-!
# Every time of the heat flow against a corner profile

Weak continuity of the actual tensor flow gives the energy inequality
and the quadratic comparison at every time for its given values.
-/

namespace JabinWang.Checks.Corner
open MeasureTheory Set Inviscid
open scoped ENNReal

theorem closed {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    let p := heatParticles N (1 / N) t
    (∃ w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2),
      ∀ s ∈ Icc 0 t, FunctionDissipation p w 0 0 (1 / N) s ∧
      absoluteKL (jointVolume N 2) (p s) + ENNReal.ofReal (1 / N : ℝ) * totalFisher p w s ≤
        absoluteKL (jointVolume N 2) (p 0)) ∧
    ClosedQuadratic p (fun _ => profile) (coefficient 2 8) 0 0 (1 / N) 8 t := by
  intro p
  have htau : 0 < (1 / N : ℝ) := by positivity
  obtain ⟨w, hw⟩ := VanishingHeat.function_solution hN ht
  have hk : EssentialKernel (0 : Fin 2 → Cell 2 → ℝ) 0 0 0 :=
    ⟨fun _ => measurable_const, fun _ _ _ => rfl, le_rfl, Or.inl (by simp),
      measurable_const, fun _ _ => rfl, by simp, (integrable_zero 2).divergence.action⟩
  obtain ⟨v, hv⟩ := theorem2_bounded_closed (EuclideanSpace.basisFun (Fin 2) ℝ)
    (by decide) ht le_rfl (by norm_num) (zero_field _) hk (by simp) (sobolev t) (equation ht.le)
  have h0 : absoluteKL (jointVolume N 2) (p 0) ≠ ∞ := by
    intro hinf
    have hi := VanishingHeat.initial hN ht.le
    rw [hinf, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top N)] at hi
    exact VanishingHeat.initial_finite hi.symm
  have hc : ContinuousOn (Function.uncurry (fun _ : ℝ => profile)) (Icc 0 t ×ˢ univ) :=
    (lipschitz.continuous.comp continuous_snd).continuousOn
  have hp : JointTraceContinuous p t :=
    (moving_tensor (heat_reference htau t) (by norm_num : (0:ℝ) < 1/2) N).trace
  obtain ⟨ha, _, hq⟩ := hv.continuous hN ht htau.le (.of_function hw 0) h0 hc hp
  refine ⟨⟨w, fun s hs => ?_⟩, ?_⟩
  · have he := ha s hs
    have hz : divergenceSize (0 : Cell 2 → ℝ) = 0 := by simp [divergenceSize]
    rw [hz, add_zero, mul_zero, ENNReal.ofReal_zero, add_zero] at he
    exact he
  · have h := hq (fun _ => rfl)
    have hg : (↑(2:ℕ) : ℝ) * (↑(2:ℕ) * (1:ℝ) / (1 / 2)) = 8 := by norm_num
    rw [hg, add_zero] at h
    exact h

end JabinWang.Checks.Corner
