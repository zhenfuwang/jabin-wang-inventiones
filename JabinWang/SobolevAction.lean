import JabinWang.TorusClip
import JabinWang.NegativeSobolev

/-!
# The action of a negative Sobolev distribution on W^{1,1}

Smoothing the test gives a canonical extension. The formula for any
bounded divergence potential and a quantitative approximation bound
make it possible to vary the distribution while holding the test fixed.
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {p : Cell d → ℝ}
  {G : Fin d → Cell d → ℝ} {B : ℝ}

/-- An integrable periodic function with all periodic weak first derivatives in L¹. -/
structure TorusW11 (p : Cell d → ℝ) (G : Fin d → Cell d → ℝ) : Prop where
  periodic : ∀ b : Fin d → ℤ, Function.Periodic p (fun j => (b j : ℝ))
  integrable : Integrable p (torusVolume d)
  periodic_grad : ∀ j, ∀ b : Fin d → ℤ, Function.Periodic (G j) (fun k => (b k : ℝ))
  integrable_grad : ∀ j, Integrable (G j) (torusVolume d)
  weak : ∀ j, TorusPartial p (G j) j

/-- The limit exists on W^{1,1} for every distribution in Definition 1. -/
noncomputable def sobolevAction (A : CellAction d ι) (a : ι) (p : Cell d → ℝ) : ℝ :=
  limUnder atTop (fun n => A a (smoothSeq volume p n))

namespace TorusW11

theorem locally_integrable (h : TorusW11 p G) : LocallyIntegrable p volume :=
  periodic_locallyIntegrable h.periodic h.integrable

theorem local_grad (h : TorusW11 p G) (j : Fin d) : LocallyIntegrable (G j) volume :=
  periodic_locallyIntegrable (h.periodic_grad j) (h.integrable_grad j)

theorem test (h : TorusW11 p G) (n : ℕ) : PeriodicTest (smoothSeq volume p n) :=
  ⟨smoothSeq_smooth h.locally_integrable n, fun b => smoothSeq_periodic (h.periodic b) n⟩

theorem test_grad (h : TorusW11 p G) (j : Fin d) (n : ℕ) :
    cellPartial j (smoothSeq volume p n) = smoothSeq volume (G j) n := by
  have hw := (h.weak j).weak_L1 h.periodic h.integrable (h.periodic_grad j) (h.integrable_grad j)
  exact funext (hw.smoothSeq h.locally_integrable n)

theorem by_parts (h : TorusW11 p G) {V : Fin d → Cell d → ℝ} {a : ι}
    (hv : ∀ j, MemLp (V j) ∞ (torusVolume d))
    (he : ∀ φ, PeriodicTest φ → A a φ =
      -(∑ j, ∫ x, V j x * cellPartial j φ x ∂torusVolume d)) :
    Tendsto (fun n => A a (smoothSeq volume p n)) atTop
      (𝓝 (-(∑ j, ∫ x, V j x * G j x ∂torusVolume d))) := by
  have ht (j) := ((smoothSeq_torus_L1 (h.local_grad j)).smul_of_bounded (hv j)).integral
  refine (tendsto_finset_sum univ fun j _ => ht j).neg.congr' (Eventually.of_forall fun n => ?_)
  simp only [he _ (h.test n), h.test_grad, smul_eq_mul, Pi.mul_apply]

theorem tendsto (h : TorusW11 p G) (hA : NegSobolev A) (a : ι) :
    Tendsto (fun n => A a (smoothSeq volume p n)) atTop (𝓝 (sobolevAction A a p)) := by
  obtain ⟨B, _, V, hv, hb⟩ := hA
  have ht := h.by_parts (V := V a)
    (fun j => memLp_top_of_bound (hb a j).1.aestronglyMeasurable B (hb a j).2.2) (hv a)
  rwa [sobolevAction, ht.limUnder_eq]

/-- The error is uniform over bounded sets in the negative Sobolev norm. -/
theorem approximation_bound (h : TorusW11 p G) (hA : PotentialSize A B) (a : ι) (m : ℕ) :
    |A a (smoothSeq volume p m) - sobolevAction A a p| ≤
      B * ∑ j, ∫ x, ‖smoothSeq volume (G j) m x - G j x‖ ∂torusVolume d := by
  obtain ⟨_, V, hv, hb⟩ := hA
  have hV (j) : MemLp (V a j) ∞ (torusVolume d) :=
    memLp_top_of_bound (hb a j).1.aestronglyMeasurable B (hb a j).2.2
  rw [sobolevAction, (h.by_parts hV (hv a)).limUnder_eq, hv a _ (h.test m)]
  simp only [h.test_grad]
  rw [neg_sub_neg, abs_sub_comm, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have hs := ((smoothSeq_torus_L1 (h.local_grad j)).terms m).integrable le_rfl
  have hi := h.integrable_grad j
  have hm : Integrable (fun x => V a j x * smoothSeq volume (G j) m x) (torusVolume d) :=
    hs.mul_of_top_right (hV j)
  have hl : Integrable (fun x => V a j x * G j x) (torusVolume d) :=
    hi.mul_of_top_right (hV j)
  rw [← integral_sub hm hl]
  simp only [← mul_sub]
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hs.sub hi).norm.const_mul B)
  filter_upwards [(hb a j).2.2] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end TorusW11
end JabinWang
