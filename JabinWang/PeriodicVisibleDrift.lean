import JabinWang.PeriodicRowAction
import JabinWang.PeriodicParticle

/-!
# Testing the velocity only in directions detected by an observable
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

/-- The smooth functions represent the drift in direction j. -/
structure Component (e : Fin d → E) (F : Cell d → E) (κ : KernelDistribution d)
    (H K : Fin d → Cell d → ℝ) (j : Fin d) : Prop where
  field : fieldComponent F e j =ᵐ[torusVolume d] H j
  kernel : ∀ ψ, PeriodicTest ψ → κ j ψ = ∫ x, K j x * ψ x ∂torusVolume d

/-- A test may ignore components that have no smooth representative. -/
def Visible (e : Fin d → E) (F : Cell d → E) (κ : KernelDistribution d)
    (H K : Fin d → Cell d → ℝ) (φ : Config N d → ℝ) : Prop :=
  ∀ j, (∀ i x, jointPartial i j φ x = 0) ∨ Component e F κ H K j

local notation "law" => particleLaw (base N d) ρ t

theorem Visible.regular (h : Visible e F κ H K φ) (σ t : ℝ) (ρ : ℝ → Config N d → ℝ) :
    regularParticleTest e F σ (fun z => φ z.2) =ᵐ[particleLaw (base N d) ρ t]
      fun z => generator (oneBody H) σ φ z.2 := by
  have hv (j : Fin d) (i : Fin N) : ∀ᵐ z ∂particleLaw (base N d) ρ t,
      jointPartial i j φ z.2 * ⟪F (z.2 i),e j⟫ = H j (z.2 i) * jointPartial i j φ z.2 := by
    rcases h j with hz|hc
    · simp [hz]
    filter_upwards [particleLaw_spatial_ae ρ t i hc.field] with z he
    exact (mul_comm _ _).trans (congrArg (· * jointPartial i j φ z.2) he)
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (hv j))] with z hz
  simp only [regularParticleTest,deriv_const',zero_add,movingTest,configurationTest,
    inner_sum,real_inner_smul_right,generator,transport,Fintype.sum_prod_type,oneBody,grad]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    hz j i)

variable [IsFiniteMeasure (particleLaw (base N d) ρ t)]

theorem Visible.row (h : Visible e F κ H K φ) (hK : ∀ j, PeriodicTest (K j))
    (hf : JointPeriodicTest φ) (i : Fin N) (j : Fin d) :
    particleAction law κ j i (fun z => jointPartial i j φ z.2) =
      ∫ z, offRow (K j) i z.2 * jointPartial i j φ z.2 ∂law := by
  rcases h j with hz|hc
  · simp only [particleAction,pairRow,hz,mul_zero,zero_mul,integral_zero,Finset.sum_const_zero,
      zero_div]
    exact Tendsto.limUnder_eq tendsto_const_nhds
  exact row_action (hK j) hc.kernel (grad_test hf (i,j)) i

theorem Visible.interaction (h : Visible e F κ H K φ) (he : Orthonormal ℝ e)
    (hK : ∀ j, PeriodicTest (K j)) (hf : JointPeriodicTest φ) :
    particleInteraction law κ e (fun z => φ z.2) =
      ∫ z, transport (pairDrift K) φ z.2 ∂law := by
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun z => offRow (K j) i z.2 * jointPartial i j φ z.2) law :=
    continuous_particle_integrable (((row_test (hK j) i).mul (grad_test hf (i,j))).1.continuous.comp
      continuous_snd)
  simp only [particleInteraction,movingTest,configuration_partial he,
    transport,Fintype.sum_prod_type,grad,pairDrift]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (hi i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (hi i)]
  exact Finset.sum_congr rfl fun j _ => h.row hK hf i j

theorem smooth_generator (H K : Fin d → Cell d → ℝ) (σ : ℝ) (φ : Config N d → ℝ) (x) :
    generator (smoothDrift H K) σ φ x =
      generator (oneBody H) σ φ x + transport (pairDrift K) φ x := by
  simp only [generator,transport,smoothDrift,add_mul,Finset.sum_add_distrib,add_assoc]

omit [IsFiniteMeasure (particleLaw (base N d) ρ t)] in
theorem Visible.balance (h : Visible e F κ H K φ) (he : Orthonormal ℝ e)
    (hH : ∀ j, PeriodicTest (H j)) (hK : ∀ j, PeriodicTest (K j))
    (hf : JointPeriodicTest φ)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 T, (∫ x, ρ s x ∂base N d) = 1)
    (heq : ∀ s ∈ Icc 0 T, ParticleEquationAt ρ ρ e F κ σ s) :
    BalanceOn ρ (smoothDrift H K) σ T φ := by
  intro s hs
  let m := particleLaw (base N d) ρ s
  haveI : IsFiniteMeasure m := particleLaw_finite hm hp
    (fun r hr => hmass r (Icc_subset_Icc_right hs.2 hr))
  have hv := (heq s hs _ (static_configuration hf)).2.2
  rw [integral_congr_ae (h.regular σ s ρ),h.interaction he hK hf] at hv
  have hi : Integrable (fun z => generator (oneBody H) σ φ z.2) m :=
    continuous_particle_integrable ((generator_test (oneBody_test hH) σ hf).1.continuous.comp
      continuous_snd)
  have hj : Integrable (fun z => transport (pairDrift K) φ z.2) m :=
    continuous_particle_integrable ((transport_test (pairDrift_test hK) hf).1.continuous.comp
      continuous_snd)
  have hu := (particleLaw_integral hs.1 hm hp (hi.add hj)).1
  have ha := (integral_add hi hj).symm.trans hu
  simp only [smooth_generator]
  exact hv.symm.trans ((add_comm _ _).trans (congrArg (_ + ·) ha))

end PeriodicFlow

end JabinWang
