import JabinWang.SolenoidalSmoothing
import JabinWang.MovingIntegrals
import JabinWang.MovingDrift
import JabinWang.ReversibleInteraction

/-!
# Cancellation on each regularized particle row
-/

namespace JabinWang

open MeasureTheory Set Existence Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {N d : ℕ} {κ τ : KernelDistribution d} {ρ : ℝ → Config N d → ℝ}
  {p : Config N d → ℝ} {T s σ : ℝ} {φ : SpaceTime N d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {w : Fin N → SpaceTime N d → E}

variable [IsFiniteMeasure (particleLaw (base N d) ρ s)]

private theorem regularized_pair_integrable (hg : MovingConfiguration φ) (i l : Fin N)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (j : Fin d) (n : ℕ) :
    Integrable (fun z => dx i j φ z * regularizedKernel κ n j (z.2 i - z.2 l))
      (particleLaw (base N d) ρ s) :=
  continuous_particle_integrable (moving_mul (dx_moving hg i j)
    (moving_relative i l ((kernelSplit_chosen hk hd).smooth_kernel n j))).smooth.continuous

theorem regularized_row_add (hg : MovingConfiguration φ) (hk : NegSobolev κ)
    (hd : NegSobolev (kernelDiv κ)) (ht : NegSobolev τ) (hu : NegSobolev (kernelDiv τ))
    (i : Fin N) (j : Fin d) (n : ℕ) :
    let m := particleLaw (base N d) ρ s
    pairRow m i (dx i j φ) (regularizedKernel (κ+τ) n j) =
      pairRow m i (dx i j φ) (regularizedKernel κ n j) +
      pairRow m i (dx i j φ) (regularizedKernel τ n j) := by
  intro m
  have he (x) : regularizedKernel (κ+τ) n j x =
      regularizedKernel κ n j x + regularizedKernel τ n j x := rfl
  have hi (l : Fin N) := regularized_pair_integrable (ρ := ρ) (s := s) hg i l hk hd j n
  have hj (l : Fin N) := regularized_pair_integrable (ρ := ρ) (s := s) hg i l ht hu j n
  simp only [pairRow,he,mul_add,fun l => integral_add (hi l) (hj l),
    Finset.sum_add_distrib,add_div,m]

/-- The cancellation is proved at every scale and for every ordered
off-diagonal pair. The law may depend on time. -/
theorem tangent_row (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ t x, 0 ≤ ρ t x) (hs : 0 ≤ s)
    (ha : ∀ᵐ t ∂volume.restrict (Icc 0 s),
      Integrable (ρ t) (base N d) ∧ TangentToLaw τ (ρ t))
    (hk : NegSobolev τ) (hd : DivergenceFreeKernel τ)
    (hg : MovingConfiguration φ) (i : Fin N) (n : ℕ) :
    (∑ j, pairRow (particleLaw (base N d) ρ s) i (dx i j φ) (regularizedKernel τ n j)) = 0 := by
  simp only [pairRow,← Finset.sum_div]
  rw [Finset.sum_comm]
  suffices he : (∑ l ∈ Finset.univ.erase i, ∑ j,
      ∫ z, dx i j φ z * regularizedKernel τ n j (z.2 i - z.2 l)
        ∂particleLaw (base N d) ρ s) = 0 by rw [he,zero_div]
  refine Finset.sum_eq_zero (fun l hl => ?_)
  have hv (j : Fin d) := particleLaw_integral hs hm hp
    (regularized_pair_integrable (ρ := ρ) (s := s) hg i l hk hd.div_mem j n)
  simp only [fun j => (hv j).1]
  rw [← intervalIntegral.integral_finset_sum (s := Finset.univ) (fun j _ => (hv j).2)]
  refine Eq.trans (intervalIntegral.integral_congr_ae_restrict (g := fun _ => 0) ?_)
    (by simp)
  rw [uIoc_of_le hs,restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ha] with t ht
  exact ht.2.pair hk hd ht.1 (hg.slice t) (Finset.ne_of_mem_erase hl).symm n

/-- Both drifts are genuine limits. Equality is established for the
finite sum at each scale before passing to these limits. -/
theorem tangent_interaction (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ t x, 0 ≤ ρ t x) (hs : 0 ≤ s)
    (ha : ∀ᵐ t ∂volume.restrict (Icc 0 s),
      Integrable (ρ t) (base N d) ∧ TangentToLaw τ (ρ t))
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (ht : NegSobolev τ) (hu : DivergenceFreeKernel τ) (he : Orthonormal ℝ e)
    (hg : MovingConfiguration φ)
    (h₁ : PairLimits (particleLaw (base N d) ρ s) κ e (movingTest e φ))
    (h₂ : PairLimits (particleLaw (base N d) ρ s) (κ+τ) e (movingTest e φ)) :
    particleInteraction (particleLaw (base N d) ρ s) (κ+τ) e φ =
      particleInteraction (particleLaw (base N d) ρ s) κ e φ := by
  simp only [PairLimits, particleInteraction, movingTest, configuration_partial he] at h₁ h₂ ⊢
  refine Finset.sum_congr rfl fun i _ => ?_
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finset_sum _ fun j _ => h₂ i j)
    (tendsto_finset_sum _ fun j _ => h₁ i j) (Eventually.of_forall (fun n => ?_))
  let m := particleLaw (base N d) ρ s
  change (∑ j, pairRow m i (dx i j φ) (regularizedKernel (κ+τ) n j)) =
    ∑ j, pairRow m i (dx i j φ) (regularizedKernel κ n j)
  simp only [m, regularized_row_add hg hk hd ht hu.div_mem, Finset.sum_add_distrib,
    tangent_row hm hp hs ha ht hu hg i n, add_zero]

end JabinWang
