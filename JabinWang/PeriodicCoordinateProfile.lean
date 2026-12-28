import JabinWang.CoordinatePrimitive
import JabinWang.PeriodicCoordinateModel
import JabinWang.WeightedImage

/-!
# Averaging integrable functions along a single retained coordinate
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


variable {m : ℕ} {c : Fin m ↪ Fin d}

/-- An integrable scalar function has a one-coordinate profile with
the same action on all bounded observables of that coordinate. The
profile admits a bounded primitive, even if the original function does
not have a bounded divergence potential. -/
theorem coordinate_profile (j : Fin d) {g : Cell d → ℝ} (hg : Integrable g (torusVolume d)) :
    ∃ k : Cell d → ℝ, Measurable k ∧ Integrable k (torusVolume d) ∧
      (∀ a : Fin d → ℤ, Function.Periodic k (fun i => (a i : ℝ))) ∧ AbsolutePotential k ∧
      ∀ f : ℝ → ℝ, BoundedObservable f →
        (∫ x, g x * f (x j) ∂torusVolume d) = ∫ x, k x * f (x j) ∂torusVolume d := by
  have hp := torus_projection j
  obtain ⟨b,hb⟩ := exists_weightedImage hp.measurable hp.quasiMeasurePreserving.absolutelyContinuous hg
  let v := fun t => b (Int.fract t)
  have hm : Measurable v := hb.measurable.comp (by fun_prop)
  have he : b =ᵐ[volume.restrict (Ico (0:ℝ) 1)] v := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact congrArg b (Int.fract_eq_self.mpr ht).symm
  have hi := hb.integrable.congr he
  refine ⟨fun x => v (x j),hm.comp hp.measurable,integrable_coordinate hi j,
    fun a x => ?_,coordinate_absolutePotential hi j,fun f hf => ?_⟩
  · simp only [v,Pi.add_apply,Int.fract_add_intCast]
  · have hu := (hb.pair hf.measurable ((hf.comp hp.measurable).weighted hg)).2
    refine hu.symm.trans (Eq.trans (integral_congr_ae (he.mul (ae_eq_refl f))) ?_)
    exact (integral_preserving hp (hm.mul hf.measurable)).symm

theorem coordinate_pair (j : Fin d) {g k : Cell d → ℝ} (hg : Integrable g (torusVolume d))
    (hk : Integrable k (torusVolume d))
    (he : ∀ f : ℝ → ℝ, BoundedObservable f →
      (∫ x, g x * f (x j) ∂torusVolume d) = ∫ x, k x * f (x j) ∂torusVolume d)
    (i : Fin N) (hf : JointPeriodicTest φ) (hr : Retained (singleAxis j) φ) :
    (∫ x, g (x i) * φ x ∂base N d) = ∫ x, k (x i) * φ x ∂base N d := by
  have hp := measurePreserving_eval (fun _ : Fin N => torusVolume d) i
  apply integral_eq_of_update (torusVolume d) i
    (hf.weighted (hp.integrable_comp_of_integrable hg))
    (hf.weighted (hp.integrable_comp_of_integrable hk))
  intro x
  let f := fun t : ℝ => φ (Function.update x i (fun _ => t))
  have hm : Measurable f := (joint_update hf x i).1.continuous.measurable.comp (by fun_prop)
  have hv (y : Cell d) : φ (Function.update x i y) = f (y j) := by
    apply hr
    funext l b
    by_cases h : l = i <;> simp [project,h,singleAxis]
  simpa only [Function.comp_apply,Function.eval,Function.update_self,hv] using
    he f ⟨hm,by obtain ⟨C,hC⟩ := hf.2.2; exact ⟨C,fun _ => hC _⟩⟩

end PeriodicFlow

end JabinWang
