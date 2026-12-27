import JabinWang.EnergyBalance
import JabinWang.EnergyInteraction
import JabinWang.EnergyDiffusion
import JabinWang.RelativeGronwall

/-!
# First order energy bounds for two reference solutions
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

variable {d : ℕ} {s t T σ τ c b B C M L R S B' C' : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {K : Fin d → Cell d → ℝ} {f D : Cell d → ℝ}
  {p q a z : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}
  {h : ℕ → ℝ}

noncomputable def growth (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ)
    (B B' C' : ℝ) : ℝ :=
  divergenceSize f + normOne D * B + 2 * kernelCost K D B' C'

theorem growth_nonneg (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ)
    (hB : 0 ≤ B) (hB' : 0 ≤ B') (hC' : 0 ≤ C') : 0 ≤ growth f K D B B' C' := by
  have hk : 0 ≤ kernelCost K D B' C' := add_nonneg
    (sum_nonneg fun j _ => mul_nonneg (normOne_nonneg (K j)) hC')
    (mul_nonneg (normOne_nonneg _) hB')
  exact add_nonneg (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (normOne_nonneg _) hB))
    (mul_nonneg (by norm_num) hk)

theorem velocity (hp : RegularDensity p P c B C)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D) (t : ℝ) :
    RelativeFlow.Divergence (flowVelocity e F K p t) (flowDivergence f D p t) :=
  ⟨flow_velocity_integrable hF hk hp t,flow_divergence_integrable hF hk hp t,
    fun _ => flow_divergence hF hk hp t⟩

theorem velocity_bound (hp : RegularDensity p P c B C)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D) (t : ℝ) :
    ∀ᵐ x ∂torusVolume d, |flowDivergence f D p t x| ≤ divergenceSize f + normOne D * B := by
  filter_upwards [ae_restrict_of_ae hF.distributional.div_bound] with x hx
  exact (abs_add_le _ _).trans (add_le_add hx
    (convolution_bound hk.divergence (r := fun y => p (t,y)) (fun y => hp.bounded (t,y)) x))

theorem rate_le {ε : ℝ} (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hε : DiffusionCost τ σ C C' ε) (t : ℝ) :
    rate e F f K D p q P Q τ σ t ≤ growth f K D B B' C' * energy p q t + d * ε := by
  have hu := Slice.of_regular hp t
  have hv := Slice.of_regular hq t
  have ha := transport_bound hu hv (velocity hp hF hk t) (velocity hq hF hk t) hk
    (velocity_bound hp hF hk t) (by
      intro j x
      rw [flowVelocity,flowVelocity,add_sub_add_left_eq_sub]
      exact convolution_sub (hk.density j) hu.value hv.value x) (by
      intro x
      rw [flowDivergence,flowDivergence,add_sub_add_left_eq_sub]
      exact convolution_sub hk.divergence hu.value hv.value x)
  rw [rate,work,mul_sub,sub_eq_add_neg,← neg_mul]
  exact add_le_add ha (hε.sum hu hv)

noncomputable def upper (d : ℕ) (A ε t X : ℝ) : ℝ :=
  exp (A * t) * X + RelativeFlow.response A t * (d * ε)

theorem estimate {ε : ℝ} (e : OrthonormalBasis (Fin d) ℝ E)
    (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    (hC' : 0 ≤ C') (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hT : 0 < T) (he : FunctionFluxEquation K F (Function.curry p) e τ T)
    (he' : FunctionFluxEquation K F (Function.curry q) e σ T)
    (hε : DiffusionCost τ σ C C' ε) (ht : t ∈ Icc 0 T) :
    energy p q t ≤ upper d (growth f K D B B' C') ε t (energy p q 0) := by
  have hg := growth_nonneg f K D ((norm_nonneg _).trans (hp.bounded 0))
    ((norm_nonneg _).trans (hq.bounded 0)) hC'
  exact RelativeFlow.gronwall (of_flux e hp hq hF hk hT he he') hg
    (ae_of_all _ (rate_le hp hq hF hk hε)) ht

end FlowEnergy

end JabinWang
