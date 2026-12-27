import JabinWang.ExistenceState
import JabinWang.ExistenceLower

/-!
# Affine observations continuous under weak convergence
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*}

/-- The weak topology only tests the density and gradient coordinates
against bounded measurable coefficients. -/
structure Observable (F : State μ J → ℝ) : Prop where
  mix : ∀ u v : Trial μ J, ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b), a + b = 1 →
    F (u.toState.mix v.toState ha hb) = a * F u.toState + b * F v.toState
  tendsto : ∀ {l : Filter (Trial μ J)} {q : State μ J},
    Converges μ l Trial.toState q → Tendsto (fun u => F u.toState) l (𝓝 (F q))

namespace Observable

variable {F G : State μ J → ℝ}

theorem const (c : ℝ) : Observable (μ := μ) (J := J) (fun _ => c) := by
  refine ⟨fun _ _ _ _ ha hb he => ?_, fun _ => tendsto_const_nhds⟩
  rw [← add_mul, he, one_mul]

theorem add (h : Observable F) (k : Observable G) :
    Observable (fun u => F u + G u) := by
  refine ⟨fun u v _ _ ha hb he => ?_, fun hc => (h.tendsto hc).add (k.tendsto hc)⟩
  rw [h.mix u v ha hb he, k.mix u v ha hb he]
  ring

theorem sub (h : Observable F) (k : Observable G) :
    Observable (fun u => F u - G u) := by
  refine ⟨fun u v _ _ ha hb he => ?_, fun hc => (h.tendsto hc).sub (k.tendsto hc)⟩
  rw [h.mix u v ha hb he, k.mix u v ha hb he]
  ring

theorem mul (h : Observable F) (c : ℝ) : Observable (fun u => c * F u) := by
  refine ⟨fun u v _ _ ha hb he => ?_, fun hc => (h.tendsto hc).const_mul c⟩
  rw [h.mix u v ha hb he]
  ring

theorem sum (s : Finset ι) {A : ι → State μ J → ℝ} (h : ∀ i, Observable (A i)) :
    Observable (fun u => ∑ i ∈ s, A i u) := by
  refine ⟨fun u v _ _ ha hb he => ?_, fun hc => tendsto_finset_sum s fun i _ => (h i).tendsto hc⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (h i).mix u v ha hb he

theorem pairing_mix {f g k : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hk : MemLp k ∞ μ) (a b : ℝ) :
    (∫ x, (a * f x + b * g x) * k x ∂μ) =
      a * (∫ x, f x * k x ∂μ) + b * (∫ x, g x * k x ∂μ) := by
  have hi : Integrable (fun x => f x * k x) μ := hf.mul_of_top_left hk
  have hj : Integrable (fun x => g x * k x) μ := hg.mul_of_top_left hk
  simp only [add_mul, mul_assoc]
  rw [integral_add (hi.const_mul a) (hj.const_mul b), integral_const_mul, integral_const_mul]

theorem density {k : Ω → ℝ} (hk : MemLp k ∞ μ) :
    Observable (fun u : State μ J => ∫ x, u.p x * k x ∂μ) :=
  ⟨fun u v _ _ _ _ _ => pairing_mix u.mass v.mass hk _ _, fun h => h.density k hk⟩

theorem current (j : J) {k : Ω → ℝ} (hk : MemLp k ∞ μ) :
    Observable (fun u : State μ J => ∫ x, u.w j x * k x ∂μ) :=
  ⟨fun u v _ _ _ _ _ => pairing_mix (u.current j) (v.current j) hk _ _, fun h => h.field j k hk⟩

end Observable

end JabinWang.Existence
