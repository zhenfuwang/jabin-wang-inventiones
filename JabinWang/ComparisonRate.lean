import JabinWang.ComparisonInteraction
import JabinWang.DriftSlices
import JabinWang.IntegralBalance

/-!
# Rates of linear functionals of the particle law
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open FirstOrder

variable {μ : Measure (State N d)}

/-- A functional of measures admits a rate if evaluating it on the
particle law up to s integrates its values on the instantaneous laws. -/
structure HasRate (q : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ)
    (A : Measure (State N d) → ℝ) : Prop where
  integrable : ∀ s ∈ Icc 0 t, IntervalIntegrable (fun a => A (particleSlice q a)) volume 0 s
  integral : ∀ s ∈ Icc 0 t,
    A (particleLaw (jointVolume N d) q s) = ∫ a in (0 : ℝ)..s, A (particleSlice q a)

namespace HasRate

variable {A D : Measure (State N d) → ℝ}

theorem observable (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x)
    {y : State N d → ℝ} (hi : Integrable y (particleLaw (jointVolume N d) q t)) :
    HasRate q t (fun μ => ∫ z, y z ∂μ) := by
  have hy (s) (hs : s ∈ Icc 0 t) := hi.mono_measure (particleLaw_mono (jointVolume N d) q hs.2)
  refine ⟨fun s hs => intervalIntegrable_particleSlice hm hp hs.1 (hy s hs), ?_⟩
  intro s hs
  rw [intervalIntegral.integral_of_le hs.1]
  exact integral_particleLaw_slices hm hp (hy s hs)

theorem add (h : HasRate q t A) (k : HasRate q t D) :
    HasRate q t (fun μ => A μ + D μ) := by
  refine ⟨fun s hs => (h.integrable s hs).add (k.integrable s hs), ?_⟩
  intro s hs
  rw [intervalIntegral.integral_add (h.integrable s hs) (k.integrable s hs),
    h.integral s hs, k.integral s hs]

theorem sub (h : HasRate q t A) (k : HasRate q t D) :
    HasRate q t (fun μ => A μ - D μ) := by
  refine ⟨fun s hs => (h.integrable s hs).sub (k.integrable s hs), ?_⟩
  intro s hs
  rw [intervalIntegral.integral_sub (h.integrable s hs) (k.integrable s hs),
    h.integral s hs, k.integral s hs]

theorem neg (h : HasRate q t A) : HasRate q t (fun μ => -A μ) := by
  refine ⟨fun s hs => (h.integrable s hs).neg, ?_⟩
  intro s hs
  rw [intervalIntegral.integral_neg, h.integral s hs]

theorem div (h : HasRate q t A) (L : ℝ) : HasRate q t (fun μ => A μ / L) := by
  refine ⟨fun s hs => (h.integrable s hs).div_const _, ?_⟩
  intro s hs
  rw [intervalIntegral.integral_div, h.integral s hs]

theorem scale (h : HasRate q t A) (L : ℝ) : HasRate q t (fun μ => L * A μ) := by
  refine ⟨fun s hs => (h.integrable s hs).const_mul _, ?_⟩
  intro s hs
  rw [intervalIntegral.integral_const_mul, h.integral s hs]

theorem sum {ι : Type*} [Fintype ι] {V : ι → Measure (State N d) → ℝ}
    (h : ∀ i, HasRate q t (V i)) :
    HasRate q t (fun μ => ∑ i, V i μ) := by
  have hi (s) (hs : s ∈ Icc 0 t) (i) (_ : i ∈ Finset.univ) := (h i).integrable s hs
  constructor
  · intro s hs
    have he : (fun a => ∑ i, V i (particleSlice q a)) =
        ∑ i, fun a => V i (particleSlice q a) := by funext a; rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum _ (hi s hs)
  intro s hs
  rw [intervalIntegral.integral_finset_sum (hi s hs)]
  exact Finset.sum_congr rfl fun i _ => (h i).integral s hs

theorem balance (h : HasRate q t A) (ht : 0 ≤ t) :
    IntegralBalance (fun s => A (particleLaw (jointVolume N d) q s))
      (fun a => A (particleSlice q a)) t := by
  refine ⟨h.integrable t (right_mem_Icc.mpr ht), fun s hs => ?_⟩
  rw [h.integral s hs, h.integral 0 (left_mem_Icc.mpr ht), intervalIntegral.integral_same, sub_zero]

end HasRate

end RoughReference

end JabinWang
