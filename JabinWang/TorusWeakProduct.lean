import JabinWang.PeriodicProductRule
import JabinWang.ScoreDensityDerivative

/-!
# Multiplying an integrable weak derivative by a bounded Sobolev function
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

theorem smooth_pair_of_bound (hi : Integrable f (torusVolume d))
    (hg : LocallyIntegrable g volume) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂volume, |g x| ≤ C) :
    Tendsto (fun n => ∫ x, f x * smoothSeq volume g n x ∂torusVolume d)
      atTop (𝓝 (∫ x, f x * g x ∂torusVolume d)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * C)
    (fun n => hi.aestronglyMeasurable.mul
      (smoothSeq_smooth hg n).continuous.aestronglyMeasurable) (hi.norm.mul_const C) ?_
    (ae_restrict_of_ae ((smoothSeq_ae hg).mono fun _ hx => hx.const_mul _))
  intro n
  exact ae_of_all _ fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (smoothSeq_bound_of_ae hC hb n x) (norm_nonneg _)

theorem integrable_times_bound (hi : Integrable f (torusVolume d))
    (hg : Integrable g (torusVolume d)) (hb : ∀ᵐ x ∂volume, |g x| ≤ C) :
    Integrable (fun x => f x * g x) (torusVolume d) :=
  hi.mul_of_top_left (memLp_top_of_bound hg.aestronglyMeasurable C (ae_restrict_of_ae hb))

theorem TorusPartial.mul_weak (h : TorusPartial u f j)
    (hi : Integrable u (torusVolume d)) (hf : Integrable f (torusVolume d))
    (hv : TorusW11 v b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂volume, |v x| ≤ B) (hc : ∀ᵐ x ∂volume, |b j x| ≤ C) :
    TorusPartial (fun x => u x * v x) (fun x => f x * v x + u x * b j x) j := by
  intro ψ hψ
  have hfψ := hψ.integrable_mul_right hf
  have huψ := hψ.integrable_mul_right hi
  have hdψ := (hψ.partial j).integrable_mul_right hi
  have H := (smooth_pair_of_bound hfψ hv.locally_integrable hB hb).add
    (smooth_pair_of_bound huψ (hv.local_grad j) hC hc)
  have K := (smooth_pair_of_bound hdψ hv.locally_integrable hB hb).neg
  have eq := tendsto_nhds_unique_of_eventuallyEq H K (Eventually.of_forall fun n => by
    have he := h.mul_test hi hf (hv.test n) ψ hψ
    rw [hv.test_grad] at he
    simp only [add_mul,mul_right_comm _ _ (ψ _),mul_right_comm _ _ (cellPartial j ψ _)] at he
    rw [integral_add ((hv.test n).integrable_mul_right hfψ)
      (by rw [← hv.test_grad]; exact ((hv.test n).partial j).integrable_mul_right huψ)] at he
    exact he)
  simp only [add_mul,mul_right_comm _ _ (ψ _),mul_right_comm _ _ (cellPartial j ψ _)]
  rw [integral_add (integrable_times_bound hfψ hv.integrable hb)
    (integrable_times_bound huψ (hv.integrable_grad j) hc)]
  exact eq

/-- Periodicity is imposed on the weak derivatives, but joint measurability
of a family of derivative witnesses is unnecessary. -/
theorem TorusW11.mul_weak (hu : TorusW11 u s) (hv : TorusW11 v b)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂volume, |v x| ≤ B)
    (hc : ∀ j, ∀ᵐ x ∂volume, |b j x| ≤ C) :
    TorusW11 (fun x => u x * v x) (fun j x => s j x * v x + u x * b j x) :=
  ⟨fun a x => congrArg₂ (· * ·) (hu.periodic a x) (hv.periodic a x),
    integrable_times_bound hu.integrable hv.integrable hb,
    fun j a x => congrArg₂ (· + ·)
      (congrArg₂ (· * ·) (hu.periodic_grad j a x) (hv.periodic a x))
      (congrArg₂ (· * ·) (hu.periodic a x) (hv.periodic_grad j a x)),
    fun j => (integrable_times_bound (hu.integrable_grad j) hv.integrable hb).add
      (integrable_times_bound hu.integrable (hv.integrable_grad j) (hc j)),
    fun j => (hu.weak j).mul_weak hu.integrable (hu.integrable_grad j) hv hB hC hb (hc j)⟩
end JabinWang
