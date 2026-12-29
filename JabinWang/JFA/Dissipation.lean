import JabinWang.JFA.FloorWork
import JabinWang.JFA.Regimes

/-!
# Entropy dissipation and a common bound for the regularized tests
-/

namespace JabinWang.JFA

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section

variable {Y ι V : Type*} [MeasurableSpace Y] [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Measure Y} {P : ℝ → Measure Y} {p : ℝ → Y → ℝ} {U S : ℝ → Y → ι → V}
  {τ σ T t D C : ℝ}

/-- Finite Boltzmann entropy and the weak entropy inequality at a trace. -/
structure DissipatesAt (m : Measure Y) (p : ℝ → Y → ℝ)
    (U : ℝ → Y → ι → V) (τ t : ℝ) : Prop where
  density : Density m (p t)
  integrable : Integrable (fun y => Real.log (p t y)) (laws m p t)
  entropy : logMean m (p t) (p t) + accumulated (laws m p) (fisher τ U) t ≤
    logMean m (p 0) (p 0)

/-- Only a.e. intermediate times enter the argument. -/
structure Dissipates (m : Measure Y) (p : ℝ → Y → ℝ)
    (U : ℝ → Y → ι → V) (τ T : ℝ) : Prop where
  nonneg : 0 ≤ τ
  initial : Density m (p 0)
  finite : Integrable (fun y => Real.log (p 0 y)) (laws m p 0)
  fisher : PathIntegrable (laws m p) (fisher τ U) T
  traces : ∀ᵐ t ∂volume.restrict (Icc 0 T), DissipatesAt m p U τ t

/-- A nonnegative common majorant on the *unregularized* scores. It must
also work after any pointwise contraction of the reference score. -/
structure LossBound (P : ℝ → Measure Y) (U S : ℝ → Y → ι → V)
    (τ σ T D : ℝ) : Prop where
  nonneg : 0 ≤ D
  bound : ∃ g : ℝ → Y → ℝ, PathIntegrable P g T ∧ accumulated P g T ≤ D ∧
    ∀ s y, 0 ≤ g s y ∧ ∀ v : ι → V, (∀ i, ‖v i‖ ≤ ‖S s y i‖) →
      -(fisher τ U s y + ∑ i, crossDiff τ σ (U s y i) (v i)) ≤ g s y

namespace LossBound

theorem of_loss {loss : V → V → ℝ} (hl : DiffusionBound τ σ loss)
    (hm : ∀ u s s' : V, ‖s'‖ ≤ ‖s‖ → loss u s' ≤ loss u s)
    (hi : PathIntegrable P (scoreCost loss U S) T)
    (hd : accumulated P (scoreCost loss U S) T ≤ D) (hn : 0 ≤ D) :
    LossBound P U S τ σ T D := by
  refine ⟨hn,_,hi,hd,fun s y => ⟨(hl.sum (U s) (S s) y).1,?_⟩⟩
  intro v hv
  unfold fisher dissipation
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => (hl (U s y i) (v i)).2.trans (hm _ _ _ (hv i))

theorem equal (hτ : 0 ≤ τ) (P : ℝ → Measure Y) (U S : ℝ → Y → ι → V) (T : ℝ) :
    LossBound P U S τ τ T 0 :=
  of_loss (diffusion_equal hτ) (fun _ _ _ _ => le_rfl)
    (zero_cost P U S T).1 (zero_cost P U S T).2.le le_rfl

theorem positive (S : ℝ → Y → ι → V) (hτ : 0 < τ) (hσ : 0 < σ)
    (hi : PathIntegrable P (fisher τ U) T) (hc : 0 ≤ C)
    (hb : accumulated P (fisher τ U) T ≤ C) :
    LossBound P U S τ σ T (mismatch τ σ * C) := by
  have hh := mismatch_nonneg hτ.le hσ.le
  have he : scoreCost (fun (u _ : V) => mismatch τ σ * (τ * ‖u‖ ^ 2)) U S =
      fun s y => mismatch τ σ * fisher τ U s y := by
    funext s y
    simp only [scoreCost, scoreSum, fisher, dissipation, Finset.mul_sum]
  refine of_loss (diffusion_positive hτ hσ) (fun _ _ _ _ => le_rfl) ?_ ?_ (mul_nonneg hh hc)
  · rw [he]; exact hi.scale _
  · rw [he,accumulated_scale]; exact mul_le_mul_of_nonneg_left hb hh

theorem vanishing (U : ℝ → Y → ι → V) (hτ : 0 ≤ τ)
    (hi : PathIntegrable P (fisher 1 S) T) (hc : 0 ≤ C)
    (hb : accumulated P (fisher 1 S) T ≤ C) :
    LossBound P U S τ 0 T (τ / 4 * C) := by
  have he : scoreCost (fun (_ s : V) => τ / 4 * ‖s‖ ^ 2) U S =
      fun s y => τ / 4 * fisher 1 S s y := by
    funext s y
    simp only [scoreCost, scoreSum, fisher, dissipation, Finset.mul_sum, one_mul]
  refine of_loss (diffusion_vanishing hτ)
    (fun _ _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (by positivity)) ?_ ?_ (by positivity)
  · rw [he]; exact hi.scale _
  · rw [he,accumulated_scale]; exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- Use the bound before removing a floor, without requiring square
integrability of the limiting reference score. -/
theorem integrated (h : LossBound P U S τ σ T D)
    (ht : t ∈ Icc 0 T) (hf : PathIntegrable P (fisher τ U) T) {A : ℝ → Y → ι → V}
    (ha : PathIntegrable P (scoreCost (crossDiff τ σ) U A) T)
    (hb : ∀ s ∈ Icc 0 T, ∀ y i, ‖A s y i‖ ≤ ‖S s y i‖) :
    -(accumulated P (fisher τ U) t +
      accumulated P (scoreCost (crossDiff τ σ) U A) t) ≤ D := by
  obtain ⟨g,hi,hl,hg⟩ := h.bound
  refine (hf.three_term ha hi ht ?_).trans
    ((hi.monotone_time ht (ae_of_all _ fun s => ae_of_all _ fun y => (hg s y).1)).trans hl)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ae_of_all _ fun y => (hg s y).2 _ (hb s hs y)

end LossBound

end
end JabinWang.JFA
