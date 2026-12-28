import JabinWang.ShearTheorem1
import Checks.ShearBoundary

/-!
# A singular shear with distinct speed and existence thresholds
-/

namespace JabinWang

namespace Checks.ShearBoundary
open MeasureTheory Filter Set Shear
open scoped ENNReal Topology

noncomputable section

def milder (N : ℕ) := initial N 3 2

variable {N : ℕ} {T σ b : ℝ} {κ : KernelDistribution 4}

/-- For a fixed external field, identify both thresholds throughout
the entire family of nonnegative bias exponents. -/
theorem thresholds (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hb : 0 ≤ b) (hb' : b < 3)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (hp : Parallel (m := 3) κ) :
    let p := initial N 3 b
    (∀ i : Fin N, Integrable (fun x => ‖drift (x i)‖)
      (lawOfDensity (base N 3) p) ↔ b < 1 / 2) ∧
    ((∃ ρ, EntropySolution ρ basis drift 0 κ σ T ∧ ρ 0 =ᵐ[base N 3] p) ↔ b < 5 / 2) ∧
    (NoFlow (m := 3) basis drift κ p ↔ 5 / 2 ≤ b) := by
  intro p
  have hb₃ : b < (↑(3:ℕ) : ℝ) := by simpa using hb'
  have hh := existence_iff (m := 3) hN (by decide) hb hb₃ (by norm_num : 0 ≤ (5:ℝ)/2)
    (by norm_num) one_pos hT hσ basis hk hd hp
  refine ⟨fun i => (initial_speed (by decide : 0 < 3) (by norm_num : 0 ≤ (5:ℝ)/2)
    hb hb₃ one_pos basis.orthonormal i).trans ?_,hh.1.trans ?_,hh.2.2.trans ?_⟩ <;>
    push_cast <;> constructor <;> intro <;> linarith

theorem success (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) :
    (∀ i : Fin N, ¬ Integrable (fun x => ‖drift (x i)‖)
      (lawOfDensity (base N 3) (milder N))) ∧
    ∃ ρ w, ParticleCurrent ρ drift T ∧
      ∀ κ, NegSobolev κ → DivergenceFreeKernel κ → Parallel (m := 3) κ →
        Realizes (milder N) ρ w basis (profile 1 (5/2)) κ σ σ T := by
  have h := thresholds (b := 2) hN hT hσ (by norm_num) (by norm_num)
    NegSobolev.zero DivergenceFreeKernel.zero (parallel_zero 3)
  obtain ⟨ρ,w,_,_,_,_,hr⟩ := Shear.theorem1 hN (by decide : 2 < 3)
    (by norm_num : 0 ≤ (2:ℝ)) (by norm_num) hT hσ le_rfl basis
  exact ⟨fun i hi => (by norm_num : ¬(2:ℝ) < 1/2) ((h.1 i).mp hi),
    ρ,w,hr (5 / 2) (by norm_num) (by norm_num) 1⟩

/-- Inside the infinite-initial-speed range only the bias changes.
Both cases have the same drift, diffusivity and interaction. -/
theorem sharp_example (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (hp : Parallel (m := 3) κ) :
    NoFlow (m := 3) basis drift κ (data N) ∧
    ∃ (ρ : ℝ → State N 3 → ℝ) (w : Fin N → Slab N 3 → E),
      Proposition1Solution (milder N) ρ w basis drift 0 κ σ σ T ∧
      ParticleCurrent ρ drift T ∧ Theorem1 ρ (fun _ _ => 1) basis drift 0 κ T σ σ 1 := by
  obtain ⟨_,ρ,w,hc,hr⟩ := success hN hT hσ
  exact ⟨(obstruction hN hp).2.2,ρ,w,(hr κ hk hd hp).solution,hc,(hr κ hk hd hp).estimate⟩

end

end Checks.ShearBoundary

end JabinWang
