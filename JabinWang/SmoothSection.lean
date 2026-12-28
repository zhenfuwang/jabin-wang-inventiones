import JabinWang.ParticleSection
import JabinWang.ConfigurationCalculus

/-!
# The joint score of a smooth positive spatial density
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}

/-- The same score is used at each time. The density need not be a
product and need not satisfy any evolution equation. -/
noncomputable def jointLogGradient (p : (Fin N → Cell d) → ℝ) (e : Fin d → E)
    (i : Fin N) (z : ℝ × (Fin N → Cell d)) : E :=
  ∑ j, (jointPartial i j p z.2 / p z.2) • e j

theorem JointPeriodicTest.particleSection {p : (Fin N → Cell d) → ℝ} (h : JointPeriodicTest p)
    (hp : ∀ x, 0 < p x) (hm : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (he : Orthonormal ℝ e) (s : ℝ) :
    ParticleSection (fun _ => p) (jointLogGradient p e) e s := by
  have hn (x) := (hp x).le
  have hm' := h.1.continuous.measurable
  haveI : IsProbabilityMeasure (particleSlice (fun _ => p) s) :=
    particleSlice_probability hn hm
  have ht (i j) : JointPeriodicTest (fun x => jointPartial i j p x / p x) :=
    joint_of_periodic ((partial_joint h i j).1.div h.1 (fun x => (hp x).ne'))
      (fun b x => congrArg₂ (· / ·) ((partial_joint h i j).2.1 b x) (h.2.1 b x))
  refine ⟨hm',hn,hm,?_,?_,?_⟩
  · have hl : JointPeriodicTest (fun x => Real.log (p x)) :=
      joint_of_periodic (h.1.log (fun x => (hp x).ne'))
        (fun b x => congrArg Real.log (h.2.1 b x))
    exact (absoluteKL_formula (ae_of_all _ hn) hm).1.mpr (h.mul hl).integral
  · intro i j φ hφ
    rw [integral_particleSlice hm' hn,integral_particleSlice hm' hn]
    refine (PeriodicFlow.by_parts h hφ (i,j)).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards with x
    change jointPartial i j p x * φ x = p x * (⟪jointLogGradient p e i (s,x), e j⟫ * φ x)
    simp only [jointLogGradient,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp he]
    simp [← mul_assoc, mul_div_cancel₀ _ (hp x).ne']
  · intro i
    exact (sum_memLp_top (e := e) (fun j => joint_memLp_top (ht i j))).mono_exponent le_top
end JabinWang
