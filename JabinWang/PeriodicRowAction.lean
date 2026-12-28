import JabinWang.PeriodicSmoothRows
import JabinWang.PeriodicParticleBudget
import JabinWang.KernelAddition
import JabinWang.FunctionKernel
import JabinWang.PotentialCurrent

/-!
# Evaluating the off-diagonal particle drift and divergence actions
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

local notation "law" => particleLaw (base N d) ρ t

variable [IsFiniteMeasure (particleLaw (base N d) ρ t)]

theorem row_action {ι : Type*} {A : CellAction d ι} {j : ι} (hu : PeriodicTest u)
    (hA : ∀ ψ, PeriodicTest ψ → A j ψ = ∫ x, u x * ψ x ∂torusVolume d)
    (hf : JointPeriodicTest φ) (i : Fin N) :
    particleAction law A j i (fun z => φ z.2) =
      ∫ z, offRow u i z.2 * φ z.2 ∂law := by
  have ha : RelativeAC law := fun i l hil => relative_ae_particleLaw ρ t i l hil
  obtain ⟨B,hB⟩ := hu.bounded
  have hi (l : Fin N) (_ : l ∈ Finset.univ.erase i) :
      Integrable (fun z => φ z.2 * u (z.2 i - z.2 l)) law :=
    continuous_particle_integrable ((hf.mul (relative_test hu i l)).1.continuous.comp continuous_snd)
  rw [particleAction_of_function (b := fun z => φ z.2) hA hu.1.continuous.measurable hu.2 hB ha i
    (continuous_particle_integrable (hf.1.continuous.comp continuous_snd)),pairRow,
    ← integral_finset_sum _ hi,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [offRow]
  rw [← Finset.mul_sum,mul_div_assoc,mul_comm]

theorem kernel_work (hK : ∀ j, PeriodicTest (K j))
    (hd : ∀ ψ, PeriodicTest ψ → kernelDiv κ () ψ =
      ∫ x, classicalDivergence K x * ψ x ∂torusVolume d) :
    kernelParticleDivergence law κ =
      ∫ z, ∑ i, offRow (classicalDivergence K) i z.2 ∂law := by
  have hD := classicalDivergence_test hK
  have hi (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (fun z => offRow (classicalDivergence K) i z.2) law :=
    continuous_particle_integrable ((row_test hD i).1.continuous.comp continuous_snd)
  rw [kernelParticleDivergence,integral_finset_sum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [mul_one] using row_action (ρ := ρ) (t := t) hD hd
    (JointPeriodicTest.const 1) i

omit [IsFiniteMeasure (particleLaw (base N d) ρ t)] in
theorem field_work
    (hf : f =ᵐ[torusVolume d] classicalDivergence H) :
    (∫ z, liftSum N (fun _ => f) z ∂law) = ∫ z, ∑ i, classicalDivergence H (z.2 i) ∂law := by
  have ha := ae_all_iff.mpr fun i => particleLaw_spatial_ae ρ t i hf
  exact integral_congr_ae (ha.mono fun _ hz => Finset.sum_congr rfl fun i _ => hz i)

theorem divergence_work (ht : 0 ≤ t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hH : ∀ j, PeriodicTest (H j)) (hK : ∀ j, PeriodicTest (K j))
    (hf : f =ᵐ[torusVolume d] classicalDivergence H)
    (hd : ∀ ψ, PeriodicTest ψ → kernelDiv κ () ψ =
      ∫ x, classicalDivergence K x * ψ x ∂torusVolume d) :
    DivergenceWork ρ f κ (smoothDrift H K) t := by
  have hi : Integrable (fun z => ∑ i, classicalDivergence H (z.2 i)) law :=
    continuous_particle_integrable ((JointPeriodicTest.sum
      (fun i => (classicalDivergence_test hH).at_label i)).1.continuous.comp continuous_snd)
  have hj : Integrable (fun z => ∑ i, offRow (classicalDivergence K) i z.2) law :=
    continuous_particle_integrable ((JointPeriodicTest.sum
      (row_test (classicalDivergence_test hK))).1.continuous.comp continuous_snd)
  have hu : Integrable (fun z => divergence (smoothDrift H K) z.2) law :=
    continuous_particle_integrable ((divergence_test (smoothDrift_test hH hK)).1.continuous.comp
      continuous_snd)
  dsimp only [DivergenceWork,work]
  rw [← (particleLaw_integral ht hm hp hu).1,field_work hf,kernel_work hK hd,← integral_add hi hj]
  exact integral_congr_ae (ae_of_all _ fun z => divergence_smooth hH hK z.2)

end PeriodicFlow

end JabinWang
