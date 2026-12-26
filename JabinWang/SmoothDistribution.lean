import JabinWang.ActionConvergence
import JabinWang.TorusMollifier
import JabinWang.DyadicGradient
import JabinWang.DivergenceSize

/-!
# Smoothing on the test side of a distribution

Convolution commutes with spatial derivatives. It transfers any
admissible potential to a potential for the smoothed distribution,
preserving its bound. Taking the infimum gives norm contraction, even
when the infimum is not attained.
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d : ℕ} {ι : Type*} {A C : CellAction d ι} {F : ℕ → CellAction d ι}
  {φ : Cell d → ℝ} {B : ℝ}

theorem PeriodicTest.w11 (h : PeriodicTest φ) :
    TorusW11 φ (fun j => cellPartial j φ) :=
  ⟨h.2, h.integrable, fun j => (h.partial j).2, fun j => (h.partial j).integrable,
    fun j _ hψ => h.parts hψ j⟩

theorem PotentialSize.smooth (h : PotentialSize A B) (n : ℕ)
    (hc : ∀ a ψ, PeriodicTest ψ → C a ψ = A a (smoothSeq volume ψ n)) :
    PotentialSize C B := by
  obtain ⟨hB, V, hv, hb⟩ := h
  have hi (a j) : Integrable (V a j) (torusVolume d) :=
    Integrable.of_bound (hb a j).1.aestronglyMeasurable B (hb a j).2.2
  refine ⟨hB, fun a j => smoothSeq volume (V a j) n, ?_, ?_⟩
  · intro a ψ hψ
    rw [hc a ψ hψ, hv a _ (hψ.w11.test n)]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [hψ.w11.test_grad j n, smoothSeq_torus_swap (hi a j)
      (hb a j).2.1 (hψ.partial j).integrable (hψ.partial j).2]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  · intro a j
    have hp := (hb a j).2.1
    have hl := periodic_locallyIntegrable hp (hi a j)
    have ha := periodic_ae_bound hp (hb a j).2.2
    exact ⟨(smoothSeq_smooth hl n).continuous.measurable, fun b => smoothSeq_periodic (hp b) n,
      ae_of_all _ (smoothSeq_bound_of_ae hB ha n)⟩

theorem NegSobolev.smooth (h : NegSobolev A) (n : ℕ)
    (hc : ∀ a ψ, PeriodicTest ψ → C a ψ = A a (smoothSeq volume ψ n)) :
    NegSobolev C ∧ negativeNorm C ≤ negativeNorm A := by
  refine ⟨?_, le_csInf (show {b | PotentialSize A b}.Nonempty from h) fun b hb =>
    (PotentialSize.smooth hb n hc).norm_le⟩
  obtain ⟨b, hb⟩ := h
  exact ⟨b, hb.smooth n hc⟩

theorem NegSobolev.smooth_tendsto (h : NegSobolev A) (a : ι) (hφ : PeriodicTest φ) :
    Tendsto (fun n => A a (smoothSeq volume φ n)) atTop (𝓝 (A a φ)) := by
  obtain ⟨B, _, V, hv, hb⟩ := h
  rw [hv a φ hφ]
  exact hφ.w11.by_parts (V := V a)
    (fun j => memLp_top_of_bound (hb a j).1.aestronglyMeasurable B (hb a j).2.2) (hv a)

theorem NegSobolev.smooth_convergence (h : NegSobolev A)
    (hf : ∀ n a ψ, PeriodicTest ψ → F n a ψ = A a (smoothSeq volume ψ n)) :
    BoundedActionConvergence F A :=
  ⟨fun n => (h.smooth n (hf n)).1, h, ⟨negativeNorm A, fun n => (h.smooth n (hf n)).2⟩,
    fun a ψ hψ => (h.smooth_tendsto a hψ).congr' (Eventually.of_forall fun n => (hf n a ψ hψ).symm)⟩

end JabinWang
