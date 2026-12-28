import JabinWang.CurrentEnvelope
import JabinWang.ExistenceCriticalEquation
import JabinWang.Proposition1Existence

/-!
# Construction with singular form-bounded drifts and arbitrary interactions
-/

namespace JabinWang

open MeasureTheory Filter Set Finset Existence
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {T σ B : ℝ} {κ : KernelDistribution d}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}
  {G : ℕ → Cell d → E}

/-- One compact solution, symmetric whenever the initial law is symmetric.
The moment coefficient uses only the two divergences, the diffusivity,
the dimension, the number of particles and the time horizon. -/
theorem UniformFormApproximation.compact (ha : UniformFormApproximation F f e G)
    (hT : 0 ≤ T) (hσ : 0 < σ) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (P : Initial N d) :
    ∃ (ρ : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E),
      ρ 0 = P.p ∧ CompactEntropySolution ρ w e F f κ σ T ∧
      ShiftedControl P.p ρ T (currentCoefficient N κ f σ T) ∧
      (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn ρ T) := by
  obtain ⟨W,Y,hs,hb⟩ := kernel_split_divergence hk hd
  let L := fun n => (⟨σ,hσ,e,he,G n,f,ha.multiplier n,ha.divergence n,κ,W,Y,_,hs⟩ : System d E)
  have hδ := currentCoefficient_pos N κ f hσ T
  have hK := (L 0).current_envelope hb N T
  obtain ⟨q,v,heq,hc,hv,hx,hl⟩ := (L 0).moment_cluster P (Ultrafilter.of atTop)
    hT L (fun _ => rfl) hK
  have hu := (L 0).critical_equation ha hF rfl hT hδ hl (Ultrafilter.of_le _)
    (fun n => (heq n).compact_equation) (fun n => ⟨(heq n).finite,(heq n).gradient⟩)
    hc hv.finite hv.gradient
  exact ⟨density P v,(L 0).vector v,density_initial _ _,
    ⟨hv.probability,hu,(L 0).distribution_gradient P hv.gradient,
      ae_of_all _ fun _ i => ((L 0).vector_measurable v i).aestronglyMeasurable,
      hv.dissipation⟩,MomentControl.shifted (hl.moment_control hc) hT hδ,hx⟩

theorem proposition1_compact_of_form_bound (hT : 0 ≤ T) (hσ : 0 < σ) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FormMultiplier (fun x => ‖F x‖)) (P : Initial N d) :
    ∃ (ρ : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E),
      ρ 0 = P.p ∧ CompactEntropySolution ρ w e F f κ σ T ∧
      ShiftedControl P.p ρ T (currentCoefficient N κ f σ T) ∧
      (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn ρ T) := by
  obtain ⟨G,ha⟩ := hF.uniform_approximation he hb
  exact ha.compact hT hσ he hk hd hF P

end

end JabinWang
