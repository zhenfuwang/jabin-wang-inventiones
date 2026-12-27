import JabinWang.ComparisonRate
import JabinWang.ComparisonFisherLimit

/-!
# The interaction and diffusion rates on every time prefix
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

theorem IntegrableTerms.rate (h : IntegrableTerms W U p g u e
    (particleLaw (jointVolume N d) q t))
    (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x) :
    HasRate q t (transposed W U p g u e) := by
  unfold transposed
  refine HasRate.add (HasRate.neg (HasRate.div (HasRate.sub ?_ ?_) _)) (HasRate.div ?_ _)
  · exact HasRate.sum fun i => HasRate.sum fun k => HasRate.observable hm hp (h.matrix i k)
  · exact HasRate.sum fun i => HasRate.sum fun k => HasRate.observable hm hp (h.column i k)
  · exact HasRate.sum fun i => HasRate.sum fun j => HasRate.observable hm hp (h.vector i j)

omit [InnerProductSpace ℝ E] in
theorem energy_rate (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (jointVolume N d) q t)) :
    HasRate q t (fun μ => scoreEnergy μ u) :=
  HasRate.sum (V := fun i μ => ∫ z, ‖u i z‖ ^ 2 ∂μ)
    fun i => HasRate.observable hm hp ((hu i).integrable_norm_pow (p := 2) (by decide))

theorem diffusion_rate (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (jointVolume N d) q t))
    (hw : ∀ i, MemLp (w i) 2 (particleLaw (jointVolume N d) q t)) (σ τ : ℝ) :
    HasRate q t (fun μ => scoreDiffusion μ u w σ τ) := by
  have hcross : HasRate q t (fun μ => scoreCross μ u w) :=
    HasRate.sum (V := fun i μ => ∫ z, ⟪u i z, w i z⟫ ∂μ)
      fun i => HasRate.observable hm hp (integrable_score_inner (hu i) (hw i))
  exact (((energy_rate hm hp hw).sub hcross).scale (τ-σ)).sub
    ((energy_rate hm hp (u := u-w) (fun i => (hu i).sub (hw i))).scale τ)

noncomputable def production (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (u : Fin N → State N d → E) (e : Fin d → E)
    (σ τ : ℝ) (μ : Measure (State N d)) : ℝ :=
  transposed W U p g u e μ +
    scoreDiffusion μ u (sample e (quotientGradient p g)) σ τ / N

theorem rate (hk : KernelSplit κ W U K) (he : Orthonormal ℝ e)
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hq : ProbabilityData q t) (hn : ∀ a x, 0 ≤ q a x)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (jointVolume N d) q t)) (σ τ : ℝ) :
    HasRate q t (production W U p g u e σ τ) := by
  have ha : Approximation (fun _ => p) (fun _ => g) p g c B C t :=
    ⟨hc, hC, fun _ => hp, hp, fun _ => tendsto_const_nhds,
      ae_of_all _ fun _ _ => tendsto_const_nhds⟩
  have hs := right_mem_Icc.mpr ht
  have hi := (ha.transposed_limit hk hq hs hu e).1
  have hb := sample_mem (hp.score hc t) he hq hs
  exact (hi.rate hq.measurable hn).add ((diffusion_rate hq.measurable hn hu hb σ τ).div N)

end RoughReference

end JabinWang
