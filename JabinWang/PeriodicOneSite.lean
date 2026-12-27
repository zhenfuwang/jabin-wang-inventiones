import JabinWang.PeriodicInvariance
import JabinWang.JointProjection
import JabinWang.TorusSeparation

/-!
# The one-particle marginal of a translation-invariant law
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

theorem single_average {g : Config 1 d → ℝ} (hg : JointPeriodicTest g) (x : Config 1 d) :
    (∫ z, g (x - fun _ => z) ∂torusVolume d) = ∫ y, g y ∂base 1 d := by
  let f := fun z : Cell d => g (fun _ => z)
  have hf (a : Fin d → ℤ) : Function.Periodic f (fun j => (a j : ℝ)) :=
    fun y => hg.2.1 (fun _ => a) (fun _ => y)
  have he (z : Cell d) : x - (fun _ => z) = fun _ => x default - z := by
    funext i
    rw [Pi.sub_apply,Subsingleton.elim i default]
  simp_rw [he]
  refine (integral_cell_sub hf (x default)).trans ?_
  exact (measurePreserving_piUnique (fun _ : Fin 1 => torusVolume d)).symm.integral_comp' g

theorem uniform_pairing (hm : (∫ x, p x ∂base N d) = 1)
    (h : ∀ z : Cell d, (∫ x, p x * φ (x - fun _ => z) ∂base N d) =
      ∫ x, p x * φ x ∂base N d)
    (hf : JointPeriodicTest φ) {A : ℝ}
    (ha : ∀ x, (∫ z, φ (x - fun _ => z) ∂torusVolume d) = A) :
    (∫ x, p x * φ x ∂base N d) = A := by
  have hi := integrable_of_integral_eq_one hm
  have hv : Measurable (fun z : Config N d × Cell d => φ (z.1 - fun _ => z.2)) :=
    hf.1.continuous.measurable.comp (measurable_fst.sub (measurable_pi_lambda _ fun _ =>
      measurable_snd))
  obtain ⟨C,hC⟩ := hf.2.2
  have hj : Integrable (fun z : Config N d × Cell d => p z.1)
      ((base N d).prod (torusVolume d)) := measurePreserving_fst.integrable_comp_of_integrable hi
  have hu : Integrable (Function.uncurry (fun x z => p x * φ (x - fun _ => z)))
      ((base N d).prod (torusVolume d)) :=
    (hj.bdd_mul hv.aestronglyMeasurable ⟨C,fun _ => (Real.norm_eq_abs _).trans_le (hC _)⟩).congr
      (ae_of_all _ fun _ => mul_comm _ _)
  have he := integral_integral_swap hu
  simp only [h,integral_const_mul,ha,integral_mul_const,hm,one_mul] at he
  simpa using he.symm

theorem Equation.uniform_one (h : Equation ρ b σ T) (hσ : 0 < σ) (hr : 0 ≤ r)
    (hd : ∀ x, -r ≤ divergence b x) (h₀ : ρ 0 =ᵐ[base N d] fun _ => 1)
    (hz : ∀ z : Cell d, ∀ a, Function.Periodic (b a) (fun _ => z))
    (ht : t ∈ Icc 0 T) (a : Fin 1 ↪ Fin N) :
    marginalDensity (torusVolume d) a (ρ t) =ᵐ[base 1 d] fun _ => 1 := by
  have hm := h.mass _ ht
  refine eq_of_joint_tests ⟨measurable_marginalDensity _ a (h.measurable t ht),
    fun _ => integral_nonneg fun _ => h.nonneg t ht _,marginalDensity_mass a hm⟩
    ⟨measurable_const,fun _ => zero_le_one,by simp⟩ (fun φ hf => ?_)
  rw [marginalDensity_test a hm hf.observable]
  simp only [one_mul]
  exact uniform_pairing hm (fun z => h.invariant hσ hr hd h₀ (hz z) ht (hf.project a))
    (hf.project a) (fun x => single_average hf (x ∘ a))

end PeriodicFlow

end JabinWang
