import JabinWang.ExistenceFormSystems

/-!
# The limiting compact equation and its entropy inequality
-/

namespace JabinWang
noncomputable section

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T K C ε : ℝ} {U : Ultrafilter ℕ} {v : Population N d T}
  {q : ℕ → Population N d T} {b g : SpaceTime N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {σ : ℝ}
  {P : Initial N d} {φ : SpaceTime N d → ℝ} {w : Fin N → SpaceTime N d → E}

variable {e : OrthonormalBasis (Fin d) ℝ E}

namespace FormSystems

variable (A : FormSystems e F f κ σ)

theorem residual_limit (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (he : ∀ n, (A.system n).Evolution P T (q n))
    (hc : ∀ n, FormControl (q n) K) (u : Test N d T) :
    Integrable (driftChange F (A.G 0) e u.val) (law v T) ∧
    (A.system 0).residual P u v + (∫ z, driftChange F (A.G 0) e u.val z ∂law v T) = 0 := by
  have ht := hl _ ((A.system 0).residual_observable P u)
  obtain ⟨hi,ha⟩ := driftChange_limit A.approx A.divergence hl hU hc u.moving
  refine ⟨hi,tendsto_nhds_unique_of_eventuallyEq (ht.add ha) tendsto_const_nhds
    (Eventually.of_forall fun n => ?_)⟩
  exact (A.residual_split P (he n).finite (he n).gradient n u).symm.trans ((he n).equation u)

theorem equation (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (he : ∀ n, (A.system n).Evolution P T (q n)) (hv : (A.system 0).Estimates P T v)
    (hc : ∀ n, FormControl (q n) K) :
    CompactParticleEquation (density P v) e F κ σ T := by
  dsimp only [CompactParticleEquation]
  intro φ hφ ht
  rw [density_law P v T,density_initial]
  let u : Test N d T := ⟨φ,hφ,ht.terminal⟩
  obtain ⟨hi,hr⟩ := A.residual_limit hl hU he hc u
  rw [A.residual P hv.finite hv.gradient] at hr
  have hz : Integrable (regularParticleTest e (A.G 0) σ φ) (law v T) :=
    ((A.system 0).regular_law hv.finite hv.gradient hφ).1
  have h := funext (regular_change F (A.G 0) e σ φ)
  rw [h,integral_add hz hi]
  refine ⟨hz.add hi,?_⟩
  have hperm {a b c d : ℝ} (h : a + (b + c) + d = 0) : b + d + c + a = 0 := by
    linarith only [h]
  exact hperm hr

include A in
theorem entropy (P : Initial N d) (hN : 0 < N) (hT : 0 < T)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    ∃ (ρ : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E),
      ρ 0 = P.p ∧ CompactEntropySolution ρ w e F f κ σ T ∧
      (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn ρ T) := by
  obtain ⟨q,v,he,hv,hx,hl⟩ := (A.system 0).cluster P (Ultrafilter.of atTop)
    hT.le A.system (A.production N T)
  have hc : ∀ n, FormControl (q n) ((T + fisherBudget N P.S κ f σ T / 4) * N) :=
    fun n => A.control hN hT hk hd (he n)
  have h := A.equation hl (Ultrafilter.of_le _) he hv hc
  exact ⟨density P v,(A.system 0).vector v,density_initial _ _,
    ⟨hv.probability,h,(A.system 0).distribution_gradient P hv.gradient,
      ae_of_all _ fun _ i => ((A.system 0).vector_measurable v i).aestronglyMeasurable,
      hv.dissipation⟩,hx⟩

end FormSystems

end Existence

end

end JabinWang
