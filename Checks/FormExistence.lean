import JabinWang.Theorem1FromForms
import JabinWang.DivergencePerturbation
import Checks.ShearWeak

/-!
# Critical existence with compression and a transverse interaction
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


def roughPart := field (m := 3) basis (power (4/3))

def compressing (x : Cell 4) := roughPart x + sine 1 x • basis 1

def compressionRate (x : Cell 4) := k * cosine 1 x

theorem roughPart_div : BoundedDivergence roughPart 0 basis :=
  divergence basis.orthonormal (power_measurable _ _) (power_periodic _)
    (power_integrable (by decide : 0 < 3) (by norm_num))

theorem compressing_div : BoundedDivergence compressing compressionRate basis := by
  simpa only [Pi.zero_apply,zero_add,sine_partial,if_true,compressing,compressionRate] using
    roughPart_div.add_component basis.orthonormal (sine_test 1) 1

theorem nonzero_div : compressionRate 0 = k ∧ 0 < k := by
  simp [compressionRate,cosine,k_pos]

theorem critical_mem :
    MemLp compressing (ENNReal.ofReal ((4:ℝ)/2)) (torusVolume 4) := by
  have hp : MemLp (power (m := 3) (4/3)) (ENNReal.ofReal ((4:ℝ)/2)) (torusVolume 3) :=
    (power_mem_iff (by decide) (by norm_num)).mpr (by norm_num)
  have ha := hp.comp_measurePreserving (transverse_preserving 3)
  have hr : MemLp roughPart (ENNReal.ofReal ((4:ℝ)/2)) (torusVolume 4) :=
    ha.of_le roughPart_div.measurable.aestronglyMeasurable
      (ae_of_all _ fun x => (norm_field basis.orthonormal _ x).le)
  have hb : MemLp (fun x : Cell 4 => sine 1 x • basis 1) ⊤ (torusVolume 4) :=
    (sine_test 1).memLp_top_cell.of_le
      ((sine_test (1 : Fin 4)).1.continuous.smul continuous_const).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [norm_smul,basis.orthonormal.norm_eq_one,mul_one])
  exact hr.add (hb.mono_exponent le_top)

theorem compressing_not_multiplier : ¬ FieldMultiplier compressing basis := by
  intro h
  have hh := h 0
  have hc : fieldComponent compressing basis 0 =
      power (m := 3) (4/3) ∘ transverse := by
    funext x
    simp [fieldComponent,compressing,roughPart,field,inner_add_left,real_inner_smul_left,
      orthonormal_iff_ite.mp basis.orthonormal]
  rw [hc,multiplier_transverse (power_measurable _ _),power_multiplier_iff (by decide)] at hh
  norm_num at hh

def crossKernel := functionKernel (fun _ : Fin 4 => cosine 0)

theorem cross_data :
    NegSobolev crossKernel ∧ NegSobolev (kernelDiv crossKernel) ∧
      ¬ Parallel (m := 3) crossKernel ∧ ¬ DivergenceFreeKernel crossKernel := by
  let u : Fin 4 → Cell 4 → ℝ := fun _ => cosine 0
  have hm (j : Fin 4) : Measurable (u j) := (cosine_test 0).1.continuous.measurable
  have hp (j : Fin 4) := (cosine_test (0 : Fin 4)).2
  have hb (j : Fin 4) (x) : |u j x| ≤ 1 := cosine_bound _ x
  have hf : FiniteEntropyDensity (torusVolume 3) (fun _ => 1) :=
    ⟨ae_of_all _ fun _ => zero_le_one,by simp,by simp⟩
  have hh : (∫ x, cosine 0 x * cosine 0 x ∂torusVolume 4) = 1 / 2 := by
    simpa only [one_mul] using transverse_square measurable_const hf
  refine ⟨functionKernel_mem hm hp zero_le_one hb (fun _ => cosine_mean _),
    functionKernel_div_mem hm hp zero_le_one hb,?_,?_⟩
  · intro ha
    have hz := ha 1 (by decide) _ (cosine_test 0)
    simp [crossKernel,functionKernel,hh] at hz
  intro hd
  have he := hd _ (sine_test 0)
  rw [kernelDiv,Finset.sum_eq_single 0] at he
  · simp only [crossKernel,functionKernel,sine_partial,if_pos,mul_left_comm _ k,
      integral_const_mul,hh] at he
    linarith [k_pos]
  · intro i _ hi
    simp [crossKernel,functionKernel,sine_partial,Ne.symm hi]
  simp

theorem critical_existence {N : ℕ} {T σ : ℝ} (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    {p : State N 3 → ℝ} (hp : FiniteEntropyDensity (base N 3) p) :
    ∃ ρ w, Theorem1Solution p ρ w basis compressing compressionRate crossKernel σ σ T :=
  theorem1_from_initial_critical hN hT hσ le_rfl basis cross_data.1 cross_data.2.1
    compressing_div (by decide) critical_mem hp.nonneg hp.mass
    ((absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite)

end

end Checks.ShearBoundary

end JabinWang
