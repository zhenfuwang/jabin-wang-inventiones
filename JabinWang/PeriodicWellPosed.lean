import JabinWang.PeriodicSmoothModel
import JabinWang.PeriodicIdentification

/-!
# Existence, uniqueness and exact dissipation for smooth particle drifts
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

variable {μ ν : ℝ → Config N d → ℝ} {v : Fin N → SpaceTime N d → E}
  {G : Cell d → E} {f' : Cell d → ℝ} {θ : ℝ}

variable {A : (Config N d → ℝ) → Prop} {ξ : ℝ → Config N d → ℝ}

theorem determines_all_ae (hp : ∀ᵐ x ∂base N d, 0 ≤ p x)
    (hm : (∫ x, p x ∂base N d) = 1) : DeterminesEntropy (fun _ => True) p := by
  have hi := (integrable_of_integral_eq_one hm).aestronglyMeasurable
  let q := fun x => max (hi.mk p x) 0
  have he : q =ᵐ[base N d] p := by
    filter_upwards [hp,hi.ae_eq_mk] with x hx hy
    exact (max_eq_left (hx.trans_eq hy)).trans hy.symm
  exact (determines_all (fun x => le_max_right _ _) ((integral_congr_ae he).trans hm)
    (hi.stronglyMeasurable_mk.measurable.max measurable_const)).congr he

/-- For smooth periodic velocities and a mean-zero interaction, the
finite-entropy solution constructed in Proposition 1 represents every
solution of Definition 2 with those data. No square integrability or
strict positivity of the initial density is required. -/
theorem smooth_well_posed (hN : 0 < N) (ht : 0 < T) (hσ : 0 < σ) (hle : σ ≤ θ)
    (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (hH : ∀ j, PeriodicTest (H j)) (hK : ∀ j, PeriodicTest (K j))
    (hz : ∀ j, (∫ x, K j x ∂torusVolume d) = 0)
    (hp : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (hi : absoluteKL (base N d) p ≠ ∞) :
    let F := smoothField e₀ H
    let f := classicalDivergence H
    let κ := functionKernel K
    ∃ μ v, Proposition1Solution p μ v e₀ F f κ σ θ T ∧
      ExactSolution (fun _ => True) μ μ v e₀ F f κ H K θ T ∧
      ∀ ρ w, CompactEntropySolution ρ w e₀ F f κ θ T →
        ρ 0 =ᵐ[base N d] p → Identifies ρ μ w v T := by
  intro F f κ
  obtain ⟨hk,hd⟩ := smooth_kernel_membership hK hz
  have hF := smooth_field_divergence e₀.orthonormal hH
  have hM := smooth_model (N := N) e₀.orthonormal hH hK
  obtain ⟨μ,v,ha⟩ := proposition1 hN ht hσ hle e₀ hk hd hF
    (smooth_field_bounded e₀.orthonormal hH) hp hm hi
  have hθ := hσ.trans_le hle
  have hx := exact_of_proposition e₀ ht.le hθ.le hM ha hi (determines_all_ae hp hm)
  exact ⟨μ,v,ha,hx,fun _ _ hρ he =>
    hx.identifies e₀ hN ht hθ hk hd hF hM hρ (he.trans ha.initial_law.symm)⟩

end PeriodicFlow

end JabinWang
