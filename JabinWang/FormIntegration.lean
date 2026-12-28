import JabinWang.TorusScore

/-!
# Quadratic estimates for integrable currents with finite Fisher information
-/

namespace JabinWang

open MeasureTheory Real Filter Set Finset
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Cell d} {b : Ω → ℝ} {H : Fin d → Ω → ℝ} {p g f k : Cell d → ℝ} {C : ℝ}

variable [IsFiniteMeasure μ]

/-- Project a law of finite Fisher information and recover the actual
absolute integral of the speed. No positive lower bound on the law
or boundedness of the velocity is assumed. -/
theorem TorusScore.integrate (h : TorusScore μ X H) (hk : FormBound k C)
    (hm : Measurable k) (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun j => (a j : ℝ))) :
    Integrable (fun z => k (X z)) μ ∧
      (∫ z, |k (X z)| ∂μ) ≤ C * scoreCost μ H := by
  have hb : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  obtain ⟨p,hw⟩ := exists_torusWeight h.measurable h.ac hb
  let u := fun x => |k x|
  have hu (a : Fin d → ℤ) : Function.Periodic u (fun j => (a j : ℝ)) :=
    fun x => congrArg abs (hp a x)
  have hl := periodic_locallyIntegrable hu hk.integrable.abs
  have ht (n) : PeriodicTest (smoothSeq volume u n) :=
    ⟨smoothSeq_smooth hl n,fun a => smoothSeq_periodic (hu a) n⟩
  let F := fun n z => smoothSeq volume u n (X z)
  have hi (n) : Integrable (F n) μ := by
    obtain ⟨B,hB⟩ := (ht n).bounded
    exact Integrable.of_bound ((ht n).1.continuous.measurable.comp
      h.measurable).aestronglyMeasurable B (ae_of_all _ fun _ => hB _)
  have hn (n) : 0 ≤ᵐ[μ] F n := ae_of_all _ fun _ =>
    le_smoothSeq hl (fun _ => abs_nonneg _) n _
  have hv (n) : (∫ z, F n z ∂μ) ≤ C * scoreCost μ H := by
    have he := smoothSeq_torus_swap hw.integrable hw.periodic hk.integrable.abs hu n
    rw [hw.test h.measurable hb (ht n)] at he
    simp only [one_mul] at he
    exact he.trans_le (h.smooth hk hw n)
  have hf := fatou_bound hi hn (continuous_abs.measurable.comp (hm.comp h.measurable))
    (h.ac (smoothSeq_ae hl)) hv
  exact ⟨(integrable_norm_iff (hm.comp h.measurable).aestronglyMeasurable).mp hf.1,hf.2⟩

theorem TorusScore.weak_critical (h : TorusScore μ X H) (hd : 2 < d) {B : ℝ}
    (hk : WeakTail (torusVolume d) ((d:ℝ)/2) k B)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun j => (a j : ℝ))) :
    Integrable (fun z => k (X z)) μ := by
  obtain ⟨_,hb⟩ := hk.formMultiplier hd
  exact (h.integrate hb hk.measurable hp).1

end JabinWang
