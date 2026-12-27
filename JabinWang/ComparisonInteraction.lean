import JabinWang.ComparisonRows

/-!
# A transposed interaction using only first spatial derivatives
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

noncomputable def matrixTerm (W : Fin d → Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (u : Fin N → State N d → E) (e : Fin d → E) (i : Fin N) (k : Fin (d*d))
    (z : State N d) :=
  component u e i (col k) z * matrixRow W p g i k z

noncomputable def vectorTerm (U : Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (u : Fin N → State N d → E) (e : Fin d → E) (i : Fin N) (j : Fin d)
    (z : State N d) :=
  (component u e i j z - quotientGradient p g z.1 j (z.2 i)) * vectorRow U p i j z

/-- The same functional evaluates the time-integrated interaction
and its instantaneous rate. A matrix entry is paired with the
particle score in the column direction at the other position. -/
noncomputable def transposed (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (u : Fin N → State N d → E) (e : Fin d → E) (μ : Measure (State N d)) : ℝ :=
  -(((∑ i, ∑ k, ∫ z, matrixTerm W p g u e i k z ∂μ) -
      ∑ i : Fin N, ∑ k, ∫ z, column W p g i k z ∂μ) / N) +
    (∑ i, ∑ j, ∫ z, vectorTerm U p g u e i j z ∂μ) / N

structure IntegrableTerms (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (u : Fin N → State N d → E) (e : Fin d → E) (μ : Measure (State N d)) : Prop where
  matrix : ∀ i k, Integrable (matrixTerm W p g u e i k) μ
  column : ∀ (i : Fin N) k, Integrable (column W p g i k) μ
  vector : ∀ i j, Integrable (vectorTerm U p g u e i j) μ

theorem BoundedLimit.difference [IsFiniteMeasure μ]
    {a b y : State N d → ℝ} {v w : ℕ → State N d → ℝ}
    (h : BoundedLimit μ v a) (k : BoundedLimit μ w b) (hy : Integrable y μ) :
    IntegralLimit μ (fun n z => (y z - v n z) * w n z) (fun z => (y z - a z) * b z) := by
  have hf := k.weight hy
  have hg := (h.mul k).integral
  simp only [sub_mul]
  refine ⟨fun n => (hf.seq n).sub (hg.seq n), hf.limit.sub hg.limit, ?_⟩
  simp only [integral_sub (hf.seq _) (hg.seq _), integral_sub hf.limit hg.limit]
  exact hf.tendsto.sub hg.tendsto

theorem Approximation.transposed_limit (h : Approximation vₙ gₙ p g c B C t)
    (hk : KernelSplit κ W U K) (hp : ProbabilityData q t) (hs : s ∈ Icc 0 t)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (jointVolume N d) q s)) (e : Fin d → E) :
    let μ := particleLaw (jointVolume N d) q s
    IntegrableTerms W U p g u e μ ∧
      Tendsto (fun n => transposed W U (vₙ n) (gₙ n) u e μ) atTop (𝓝 (transposed W U p g u e μ)) := by
  intro μ
  haveI : IsFiniteMeasure μ := hp.spacetime_finite hs.2
  have hi (i j) : Integrable (component u e i j) μ :=
    ((hu i).integrable (by norm_num)).inner_const _
  have hm (i k) := (h.matrix hk q hs i k).weight (hi i (col k))
  have hc (i k) := (h.column_limit hk q hs i k).integral
  have hv (i j) := (h.at_particle q hs i j).difference (h.vector hk μ i j) (hi i j)
  refine ⟨⟨fun i k => (hm i k).limit, fun i k => (hc i k).limit, fun i j => (hv i j).limit⟩, ?_⟩
  unfold transposed
  refine Tendsto.add (Tendsto.neg (Tendsto.div_const (Tendsto.sub ?_ ?_) _)) (Tendsto.div_const ?_ _)
  · exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun k _ => (hm i k).tendsto
  · exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun k _ => (hc i k).tendsto
  · exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => (hv i j).tendsto

end RoughReference

end JabinWang
