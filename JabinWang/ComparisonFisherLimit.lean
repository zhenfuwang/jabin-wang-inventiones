import JabinWang.ComparisonApproximation

/-!
# Strong convergence of sampled reference scores in the particle law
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

theorem sample_mem (hg : RegularGradient g C t) (he : Orthonormal ℝ e)
    (hp : ProbabilityData q t) (hs : s ∈ Icc 0 t) (i : Fin N) :
    MemLp (sample e g i) 2 (particleLaw (jointVolume N d) q s) := by
  haveI := hp.spacetime_finite hs.2
  refine (memLp_top_of_bound
    ((gradient_measurable e hg.measurable).comp_measurable
      (timePosition_measurable i)).aestronglyMeasurable (d * C) ?_).mono_exponent le_top
  filter_upwards [prefix_time q hs.2] with z hz
  exact hg.norm he (z := timePosition i z) hz

theorem information_continuous (hg : RegularGradient g C t) (he : Orthonormal ℝ e)
    (ht : 0 ≤ t) (hp : ProbabilityData q t) (hn : ∀ a x, 0 ≤ q a x)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (jointVolume N d) q t)) :
    ContinuousOn (relativeInformation (jointVolume N d) q u (sample e g)) (Icc 0 t) := by
  have hb := sample_mem hg he hp (right_mem_Icc.mpr ht)
  refine ContinuousOn.div_const (continuousOn_finset_sum _ fun i _ => ?_) _
  exact continuousOn_particleLaw_integral ht hp.measurable hn
    (((hu i).sub (hb i)).integrable_norm_pow (p := 2) (by decide))

theorem energy_gap_limit (hg : GradientLimit gₙ g C t) (he : Orthonormal ℝ e)
    (hp : ProbabilityData q t) (hs : s ∈ Icc 0 t)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (jointVolume N d) q s)) :
    Tendsto (fun n => scoreEnergy (particleLaw (jointVolume N d) q s) (u - sample e (gₙ n)))
      atTop (𝓝 (scoreEnergy (particleLaw (jointVolume N d) q s) (u - sample e g))) := by
  let μ := particleLaw (jointVolume N d) q s
  haveI := hp.spacetime_finite hs.2
  unfold scoreEnergy
  refine tendsto_finset_sum Finset.univ fun i _ => ?_
  let L : ℝ := d * C
  have hdom : Integrable (fun z => 2 * ‖u i z‖ ^ 2 + 2 * L ^ 2) μ :=
    (((hu i).integrable_norm_pow (p := 2) (by decide)).const_mul 2).add (integrable_const _)
  refine tendsto_integral_of_dominated_convergence _ ?_ hdom ?_ ?_
  · exact fun n => (((hu i).sub (sample_mem (hg.seq n) he hp hs i)).integrable_norm_pow
      (p := 2) (by decide)).aestronglyMeasurable
  · intro n
    filter_upwards [prefix_time q hs.2] with z hz
    change ‖‖u i z - sample e (gₙ n) i z‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb : ‖sample e (gₙ n) i z‖ ≤ L := (hg.seq n).norm he (z := timePosition i z) hz
    refine (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add le_rfl hb)) 2).trans ?_
    nlinarith only [sq_nonneg (‖u i z‖ - L)]
  · filter_upwards [particleLaw_ae_cell q hs hg.tendsto] with z hz
    have hb := gradient_tendsto (u := gₙ) (g := g) (z := timePosition i z) e (hz i)
    exact ((tendsto_const_nhds (x := u i z)).sub hb).norm.pow 2

theorem information_limit (hg : GradientLimit gₙ g C t) (he : Orthonormal ℝ e)
    (hp : ProbabilityData q t) (hs : s ∈ Icc 0 t)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (jointVolume N d) q s)) :
    Tendsto (fun n => relativeInformation (jointVolume N d) q u (sample e (gₙ n)) s)
      atTop (𝓝 (relativeInformation (jointVolume N d) q u (sample e g) s)) :=
  (energy_gap_limit hg he hp hs hu).div_const _

theorem Approximation.information (h : Approximation vₙ gₙ p g c B C t)
    (hpath : Slab q w e F f κ W U τ t) (hs : s ∈ Icc 0 t) :
    Tendsto (fun n => relativeInformation (jointVolume N d) q (densityScore q w)
        (sample e (quotientGradient (vₙ n) (gₙ n))) s) atTop
      (𝓝 (relativeInformation (jointVolume N d) q (densityScore q w)
        (sample e (quotientGradient p g)) s)) :=
  information_limit h.scores hpath.basis hpath.probability hs
    (hpath.testing.coordinates hpath.basis hs (hpath.finite s hs).fisher).1

end RoughReference

end JabinWang
