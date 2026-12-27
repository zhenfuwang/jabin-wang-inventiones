import JabinWang.DelortEstimate
import JabinWang.InverseDistance
import JabinWang.FunctionEstimate

/-!
# Integrability of both classes of velocities in Theorem 2

The bounds are on chosen periodic representatives. No zero-mean
condition is used. The singular case uses the weak Lᵈ estimate at the
origin, which gives integrability precisely in dimensions above one.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ} {A L : ℝ}

namespace Inviscid

def VelocityBound (K : Fin d → Cell d → ℝ) (A : ℝ) : Prop :=
  (∀ j u, |K j u| ≤ A) ∨ (1 < d ∧ OddVelocity K A)

theorem VelocityBound.integrable (h : VelocityBound K A)
    (hm : ∀ j, Measurable (K j)) (i : Fin d) : Integrable (K i) (torusVolume d) := by
  rcases h with hb | ⟨hd, hk⟩
  · exact (integrable_const A).mono' (hm i).aestronglyMeasurable (ae_of_all _ (hb i))
  have hA := hk.nonneg
  exact (LorentzBound.of_inverseDistance (show 0 < A + 1 by positivity) (hm i)
    (ae_of_all _ fun x => (hk.size i x).trans (le_add_of_nonneg_right zero_le_one))).integrable hd

theorem VelocityBound.kernel (h : VelocityBound K A)
    (hm : ∀ j, Measurable (K j))
    (hp : ∀ j, ∀ b : Fin d → ℤ, Function.Periodic (K j) (fun k => (b k : ℝ)))
    (hD : Measurable D) (hpD : ∀ b : Fin d → ℤ, Function.Periodic D (fun k => (b k : ℝ)))
    (hb : ∀ u, |D u| ≤ L)
    (hw : ∀ φ, PeriodicTest φ → kernelDiv (functionKernel K) () φ =
      ∫ x, D x * φ x ∂torusVolume d) : IntegrableKernel K D :=
  ⟨hm, hp, h.integrable hm, hD, hpD, (integrable_const L).mono' hD.aestronglyMeasurable
    (ae_of_all _ hb), hw⟩

end Inviscid

namespace KernelDensity

variable {ι : Type*} {κ : CellAction d ι} {i : ι} {k : Cell d → ℝ}

private theorem integrable_change (h : KernelDensity κ i k) {f : Cell d → Cell d}
    (hm : MeasurePreserving f volume volume) (he : MeasurableEmbedding f) (hc : Continuous f) :
    Integrable (fun x => k (f x)) (torusVolume d) := by
  let S := univ.pi fun _ : Fin d => Ico (0 : ℝ) 1
  apply (hm.integrableOn_image he (f := k) (s := S)).mp
  have hL := periodic_locallyIntegrable h.periodic h.integrable
  have ht : IsCompact (f '' Icc (0 : Cell d) 1) := isCompact_Icc.image hc
  exact (hL.integrableOn_isCompact ht).mono_set (image_mono fun _ hx =>
    ⟨fun j => (hx j (mem_univ _)).1, fun j => (hx j (mem_univ _)).2.le⟩)

theorem left (h : KernelDensity κ i k) (x : Cell d) :
    Integrable (fun z => k (x - z)) (torusVolume d) :=
  h.integrable_change (Measure.measurePreserving_sub_left volume x)
    (Homeomorph.subLeft x).isClosedEmbedding.measurableEmbedding (continuous_const.sub continuous_id)

theorem right (h : KernelDensity κ i k) (z : Cell d) :
    Integrable (fun x => k (x - z)) (torusVolume d) :=
  h.integrable_change (measurePreserving_sub_right volume z)
    (Homeomorph.subRight z).isClosedEmbedding.measurableEmbedding (continuous_id.sub continuous_const)

theorem pair (h : KernelDensity κ i k) :
    Integrable (fun p : Cell d × Cell d => k (p.1 - p.2))
      ((torusVolume d).prod (torusVolume d)) := by
  refine (integrable_prod_iff
    (h.measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mpr
      ⟨ae_of_all _ h.left, ?_⟩
  exact (integrable_const (∫ x, ‖k x‖ ∂torusVolume d)).congr (ae_of_all _ fun x =>
    (integral_cell_sub (f := fun y => ‖k y‖) (fun b y => congrArg norm (h.periodic b y)) x).symm)

end KernelDensity

end JabinWang
