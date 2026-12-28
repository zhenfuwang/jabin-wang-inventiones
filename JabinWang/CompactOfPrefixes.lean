import JabinWang.TangentDynamics

/-!
# Compact tests follow from balances on open time prefixes
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

variable {μ ν : ℝ → Config N d → ℝ} {v : Fin N → SpaceTime N d → E}
  {G : Cell d → E} {f' : Cell d → ℝ} {θ : ℝ}

variable {A : (Config N d → ℝ) → Prop} {ξ : ℝ → Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d}

/-- The last slice and the integrability of the external current
at the right endpoint play no role in a compactly supported test. -/
theorem compact_of_prefixes (hT : 0 < T)
    (h : ∀ t ∈ Ioo 0 T, ParticleEquationAt ρ μ e F κ σ t) :
    CompactParticleEquation ρ e F κ σ T := by
  intro g hg hc
  obtain ⟨s,hs,hz⟩ := hc.cut hT
  obtain ⟨u,hu,ht⟩ := exists_between hs.2
  obtain ⟨_,hi,he⟩ := h u ⟨hs.1.trans hu,ht⟩ g hg
  have hv (i : Fin N) (z : SpaceTime N d) (ht : u < z.1) : (movingTest e g).grad i z = 0 :=
    movingTest_grad_zero (hz z.1 (hu.trans ht)) i z.2
  have hr (z : SpaceTime N d) (ht : u < z.1) : regularParticleTest e F σ g z = 0 := by
    have ha : (fun r => g (r,z.2)) =ᶠ[𝓝 z.1] fun _ => 0 :=
      (lt_mem_nhds (hu.trans ht)).mono fun r hr => hz r hr z.2
    simp [regularParticleTest,ha.deriv_eq,hz z.1 (hu.trans ht),jointLaplacian,fun i => hv i z ht]
  have hk : particleInteraction (particleLaw (base N d) ρ T) κ e g =
      particleInteraction (particleLaw (base N d) ρ u) κ e g := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hb (z : SpaceTime N d) (ht : u < z.1) :
        ⟪(movingTest e g).grad i z,e j⟫ = 0 := by rw [hv i z ht,inner_zero_left]
    simp only [particleAction,pairRow_extend ht.le hb]
  refine ⟨integrable_particleLaw_extend ht.le hr hi,?_⟩
  rw [← integral_particleLaw_extend ht.le hr,hk]
  simpa only [hz u hu,mul_zero,integral_zero] using he

end JabinWang
