import JabinWang.ComparisonRates

/-!
# The signed diffusion term under score convergence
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

variable {μ : Measure (ℝ × (Fin N → Cell d))}

theorem diffusion_eq (hu : ∀ i, MemLp (u i) 2 μ)
    (hw : ∀ i, MemLp (w i) 2 μ) (σ τ : ℝ) :
    scoreDiffusion μ u w σ τ =
      (τ-σ)/2 * (scoreEnergy μ w - scoreEnergy μ u) - (τ+σ)/2 * scoreEnergy μ (u-w) := by
  rw [scoreDiffusion, scoreEnergy_sub hu hw]
  ring

theorem diffusion_limit (hg : GradientLimit gₙ g C t) (he : Orthonormal ℝ e)
    (hp : ProbabilityData q t) (hs : s ∈ Icc 0 t)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (jointVolume N d) q s)) (σ τ : ℝ) :
    let m := particleLaw (jointVolume N d) q s
    Tendsto (fun n => scoreDiffusion m u (sample e (gₙ n)) σ τ)
      atTop (𝓝 (scoreDiffusion m u (sample e g) σ τ)) := by
  intro m
  have hgap := energy_gap_limit hg he hp hs hu
  have ha := energy_gap_limit (u := (0 : Fin N → State N d → E)) hg he hp hs
    (fun _ => MemLp.zero)
  have hn (v : Fin N → State N d → E) : scoreEnergy m (0 - v) = scoreEnergy m v := by
    simp only [zero_sub, scoreEnergy, Pi.neg_apply, norm_neg]
  dsimp only [m] at hn ⊢
  simp only [hn] at ha
  have hv (n) := sample_mem (hg.seq n) he hp hs
  have hb := sample_mem hg.limit he hp hs
  simp only [diffusion_eq hu (hv _) σ τ, diffusion_eq hu hb σ τ]
  exact ((ha.sub_const _).const_mul _).sub (hgap.const_mul _)

end RoughReference

end JabinWang
