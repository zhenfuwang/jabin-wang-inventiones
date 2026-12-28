import JabinWang.SingleParticleCell
import JabinWang.InviscidSmoothParts

/-!
# The scalar generator on a singleton configuration
-/

namespace JabinWang

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace SingleParticle

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {f g : Cell d → ℝ}
  {ρ : ℝ → (Fin 1 → Cell d) → ℝ} {φ : ℝ × Cell d → ℝ}
  {σ T s : ℝ} {w : Fin 1 → ℝ × (Fin 1 → Cell d) → E}

noncomputable def drift (e : Fin d → E) (F : Cell d → E) (σ : ℝ)
    (φ : ℝ × Cell d → ℝ) (s : ℝ) (x : Cell d) : ℝ :=
  ∑ j, (⟪F x,e j⟫ * cellPartial j (fun y => φ (s,y)) x +
    σ * cellPartial j (cellPartial j (fun y => φ (s,y))) x)

theorem regular (h : Test φ) (he : Orthonormal ℝ e)
    (F : Cell d → E) (σ s : ℝ) (x : Cell d) :
    regularParticleTest e F σ (movingSum 1 φ) (s,embed x) =
      timeDerivative φ (s,x) + drift e F σ φ s x := by
  rw [h.regular he]
  have hs (j : Fin d) := congrFun (h.partial s j) x
  have hl (j : Fin d) : spacePartial j (spacePartial j φ) (s,x) =
      cellPartial j (cellPartial j (fun y => φ (s,y))) x := by
    rw [← h.partial s j]
    exact congrFun ((h.derivative j).partial s j) x
  simp only [movingSum, Fin.sum_univ_one, embed, transport, gradientVector, inner_sum,
    real_inner_smul_right, testGradient, hs, testLap, hl, drift, Finset.sum_add_distrib,
    Finset.mul_sum, add_assoc, mul_comm (cellPartial _ _ _)]

theorem zero_velocity (e : Fin d → E) (F : Cell d → E) (r : ℝ → Cell d → ℝ)
    (s : ℝ) (j : Fin d) (x : Cell d) :
    torusVelocity 0 F r e s j x = ⟪F x, e j⟫ := by
  have h : limUnder atTop (fun _ : ℕ => (0 : ℝ)) = 0 := tendsto_const_nhds.limUnder_eq
  simp [torusVelocity,kernelConvolution,h]

theorem flux (h : Test φ) (r : ℝ → Cell d → ℝ)
    (hi : Integrable (r s) (torusVolume d))
    (hc : ∀ j, Integrable (fun x => r s x * ⟪F x,e j⟫) (torusVolume d)) (σ : ℝ) :
    Integrable (fun x => r s x * drift e F σ φ s x) (torusVolume d) ∧
      (∫ x, r s x * drift e F σ φ s x ∂torusVolume d) =
        cellFluxAction (r s) (torusVelocity 0 F r e s) σ (fun y => φ (s,y)) := by
  have hψ := h.slice s
  have ht (j) := (hψ.partial j).integrable_mul_right (hc j)
  have hd (j) := ((hψ.partial j).partial j).integrable_mul_right hi
  simp only [drift,Finset.mul_sum,mul_add,← mul_assoc,zero_velocity,cellFluxAction]
  have hl (j) : Integrable (fun x => r s x * σ *
      cellPartial j (cellPartial j (fun y => φ (s,y))) x) (torusVolume d) := by
    simpa only [mul_left_comm σ, mul_assoc] using (hd j).const_mul σ
  refine ⟨integrable_finset_sum _ (fun j _ => (ht j).add (hl j)),?_⟩
  refine (integral_finset_sum Finset.univ (fun j _ => (ht j).add (hl j))).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  rw [integral_add (ht j) (hl j),← integral_const_mul]
  simp only [mul_left_comm σ, mul_assoc]

end SingleParticle

end JabinWang
