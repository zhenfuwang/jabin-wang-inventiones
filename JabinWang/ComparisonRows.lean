import JabinWang.ComparisonSampling
import JabinWang.MatrixTransfer

/-!
# Stability of the reversed empirical rows and the column correction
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

theorem BoundedLimit.empirical {V : ℕ → ℝ → Cell d → Cell d → ℝ}
    {A : ℝ → Cell d → Cell d → ℝ} (i : Fin N)
    (h : ∀ l, BoundedLimit μ (fun n z => V n z.1 (z.2 i) (z.2 l))
      (fun z => A z.1 (z.2 i) (z.2 l))) :
    BoundedLimit μ (fun n z => empiricalRowMean (V n z.1) i z.2)
      (fun z => empiricalRowMean (A z.1) i z.2) :=
  (BoundedLimit.sum (V := fun l n (z : State N d) => V n z.1 (z.2 i) (z.2 l))
    (A := fun l (z : State N d) => A z.1 (z.2 i) (z.2 l)) h).div_const N

noncomputable def vectorRow (U : Fin d → Cell d → ℝ) (p : ℝ × Cell d → ℝ)
    (i : Fin N) (j : Fin d) (z : State N d) :=
  fluct (Function.curry p z.1) (fun x y => U j (x-y)) i z

noncomputable def matrixRow (W : Fin d → Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (i : Fin N) (k : Fin (d*d)) (z : State N d) :=
  fluct (Function.curry p z.1)
    (reversed (kernelFields W 0 g 0 z.1) (Function.curry p z.1) k) i z

noncomputable def column (W : Fin d → Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (i : Fin N) (k : Fin (d*d)) (z : State N d) :=
  columnMean (kernelFields W 0 g 0 z.1) (Function.curry p z.1) k (z.2 i)

namespace Approximation

variable (h : Approximation vₙ gₙ p g c B C t) (hk : KernelSplit κ W U K)
include h hk

theorem vector (μ : Measure (State N d)) (i : Fin N) (j : Fin d) :
    BoundedLimit μ (fun n => vectorRow U (vₙ n) i j) (vectorRow U p i j) := by
  let f (z : State N d × Cell d) := U j (z.1.2 i - z.2)
  have hm : Measurable f := (hk.vector_meas j).comp (by fun_prop)
  have hv := h.average (μ := μ) (BoundedLimit.fixed hm (fun z => hk.vector_bound j _))
  let A (p : ℝ × Cell d → ℝ) a := rowFluctuation (law (Function.curry p a)) (fun x y => U j (x-y))
  refine BoundedLimit.empirical (V := fun n => A (vₙ n)) (A := A p) i fun l => ?_
  have hu : Measurable (fun z : State N d => U j (z.2 i - z.2 l)) :=
    (hk.vector_meas j).comp (by fun_prop)
  exact (BoundedLimit.fixed hu (fun _ => hk.vector_bound j _)).sub hv

theorem matrix (q : ℝ → (Fin N → Cell d) → ℝ) (hs : s ∈ Icc 0 t)
    (i : Fin N) (k : Fin (d*d)) :
    BoundedLimit (particleLaw (jointVolume N d) q s)
      (fun n => matrixRow W (vₙ n) (gₙ n) i k) (matrixRow W p g i k) := by
  have hm : Measurable (fun z : State N d × Cell d => W (row k) (col k) (z.2 - z.1.2 i)) :=
    (hk.matrix_meas _ _).comp (by fun_prop)
  have hv := h.average ((h.at_cell q hs (row k)).mul
    (BoundedLimit.fixed hm (fun _ => hk.matrix_bound _ _ _)))
  let A (p : ℝ × Cell d → ℝ) g a := rowFluctuation (law (Function.curry p a))
    (reversed (kernelFields W 0 g 0 a) (Function.curry p a) k)
  refine BoundedLimit.empirical (V := fun n => A (vₙ n) (gₙ n)) (A := A p g) i fun l => ?_
  have hu : Measurable (fun z : State N d => W (row k) (col k) (z.2 l - z.2 i)) :=
    (hk.matrix_meas _ _).comp (by fun_prop)
  exact ((h.at_particle q hs l (row k)).mul
    (BoundedLimit.fixed hu (fun _ => hk.matrix_bound _ _ _))).sub hv

theorem column_limit (q : ℝ → (Fin N → Cell d) → ℝ) (hs : s ∈ Icc 0 t)
    (i : Fin N) (k : Fin (d*d)) :
    BoundedLimit (particleLaw (jointVolume N d) q s)
      (fun n => column W (vₙ n) (gₙ n) i k) (column W p g i k) := by
  have hm : Measurable (fun z : State N d × Cell d => W (row k) (col k) (z.1.2 i - z.2)) :=
    (hk.matrix_meas _ _).comp (by fun_prop)
  exact h.average ((h.at_cell q hs (col k)).mul ((h.at_particle q hs i (row k)).lift.mul
    (BoundedLimit.fixed hm (fun _ => hk.matrix_bound _ _ _))))

end Approximation

end RoughReference

end JabinWang
