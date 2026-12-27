import JabinWang.ExistenceObservable
import JabinWang.ExistenceTruncation

/-!
# Weak continuity of integrated linear expressions
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*} {F G : State μ J → Ω → ℝ}

/-- An expression in density and current with bounded coefficients.
Testing against another bounded factor preserves weak continuity. -/
structure Integrand (F : State μ J → Ω → ℝ) : Prop where
  integrable : ∀ v, Integrable (F v) μ
  pair : ∀ k, MemLp k ∞ μ → Observable (fun v => ∫ x, F v x * k x ∂μ)

namespace Integrand

theorem density : Integrand (μ := μ) (J := J) (fun v => v.p) :=
  ⟨State.mass, fun _ => Observable.density⟩

theorem current (j : J) : Integrand (μ := μ) (fun v => v.w j) :=
  ⟨fun v => v.current j, fun _ => Observable.current j⟩

theorem observable (h : Integrand F) : Observable (fun v => ∫ x, F v x ∂μ) := by
  simpa only [mul_one] using h.pair (fun _ => 1) (memLp_top_const _)

theorem mul (h : Integrand F) {a : Ω → ℝ} (ha : MemLp a ∞ μ) :
    Integrand (fun v x => F v x * a x) := by
  refine ⟨fun v => (h.integrable v).mul_of_top_left ha, fun k hk => ?_⟩
  simp only [mul_assoc]
  exact h.pair _ (bounded_product ha hk)

theorem add (h : Integrand F) (g : Integrand G) :
    Integrand (fun v x => F v x + G v x) := by
  refine ⟨fun v => (h.integrable v).add (g.integrable v), fun k hk => ?_⟩
  have he (v) : (∫ x, (F v x + G v x) * k x ∂μ) =
      (∫ x, F v x * k x ∂μ) + (∫ x, G v x * k x ∂μ) := by
    simp only [add_mul]
    exact integral_add ((h.mul hk).integrable v) ((g.mul hk).integrable v)
  simp_rw [he]
  exact (h.pair k hk).add (g.pair k hk)

theorem sub (h : Integrand F) (g : Integrand G) :
    Integrand (fun v x => F v x - G v x) := by
  refine ⟨fun v => (h.integrable v).sub (g.integrable v), fun k hk => ?_⟩
  have he (v) : (∫ x, (F v x - G v x) * k x ∂μ) =
      (∫ x, F v x * k x ∂μ) - (∫ x, G v x * k x ∂μ) := by
    simp only [sub_mul]
    exact integral_sub ((h.mul hk).integrable v) ((g.mul hk).integrable v)
  simp_rw [he]
  exact (h.pair k hk).sub (g.pair k hk)

theorem sum {A : ι → State μ J → Ω → ℝ} (s : Finset ι) (h : ∀ i, Integrand (A i)) :
    Integrand (fun v x => ∑ i ∈ s, A i v x) := by
  refine ⟨fun v => integrable_finset_sum _ fun i _ => (h i).integrable v, fun k hk => ?_⟩
  have he (v) : (∫ x, (∑ i ∈ s, A i v x) * k x ∂μ) =
      ∑ i ∈ s, ∫ x, A i v x * k x ∂μ := by
    simp only [Finset.sum_mul]
    exact integral_finset_sum _ fun i _ => ((h i).mul hk).integrable v
  simp_rw [he]
  exact Observable.sum _ fun i => (h i).pair k hk

end Integrand

end JabinWang.Existence
