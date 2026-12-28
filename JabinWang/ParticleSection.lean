import JabinWang.SignedTransfer
import JabinWang.PowerDivergence
import JabinWang.ParticleKL

/-!
# Common fixed-time hypotheses for the two interaction estimates
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}

/-- A single spatial probability law with finite entropy and a square
integrable score. No evolution equation or permutation symmetry is used. -/
structure ParticleSection (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (u : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (s : ℝ) : Prop where
  measurable : Measurable (ρ s)
  nonneg : ∀ x, 0 ≤ ρ s x
  mass : (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1
  entropy : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ s) ≠ ∞
  joint : JointScore (particleSlice ρ s) u e
  energy : ∀ i, MemLp (u i) 2 (particleSlice ρ s)

namespace ParticleSection

theorem probability (h : ParticleSection ρ u e s) : IsProbabilityMeasure (particleSlice ρ s) :=
  particleSlice_probability h.nonneg h.mass

theorem scored (h : ParticleSection ρ u e s) : ScoredLaw (particleSlice ρ s) u e := by
  haveI := h.probability
  exact scored_particleSlice h.joint fun i => (h.energy i).integrable (by norm_num)

theorem change (h : ParticleSection ρ u e s) (hr : RelativeFlow.State r g c G)
    (f : ℝ × (Fin N → Cell d) → ℝ) :
    (∫ x, density ρ s r x * f (s,x) ∂Measure.pi fun _ => law r) =
        (∫ z, f z ∂particleSlice ρ s) ∧
    (Integrable (fun x => density ρ s r x * f (s,x)) (Measure.pi fun _ => law r) ↔
      Integrable f (particleSlice ρ s)) := by
  have hp := withDensity_productDensity N (fun x => (hr.pos x).le) hr.continuous.measurable hr.mass
  have hz (x : Fin N → Cell d) : 0 < productDensity N r x := prod_pos fun _ _ => hr.pos _
  have he := ratio_change (ρ := ρ s) (ae_of_all _ fun x => (hz x).le) (integral_productDensity N hr.mass)
    (ae_of_all _ fun x hx => ((hz x).ne' hx).elim) (fun x => f (s,x))
  rw [hp] at he
  refine ⟨he.1.trans (integral_particleSlice h.measurable h.nonneg f).symm,
    he.2.trans ?_⟩
  rw [particleSlice, (measurableEmbedding_prodMk_left s).integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' h.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (h.nonneg _),smul_eq_mul]

theorem tilted (h : ParticleSection ρ u e s) (hr : RelativeFlow.State r g c G) (hN : 0 < N) :
    FiniteEntropyDensity (Measure.pi fun _ => law r) (density ρ s r) ∧
    normalizedEntropy N (Measure.pi fun _ => law r) (density ρ s r) =
      particleEntropy (torusVolume d) (ρ s) r := by
  have hn := ae_of_all (Measure.pi fun _ : Fin N => torusVolume d) h.nonneg
  obtain ⟨A,hA⟩ := hr.logDensity.log_bound
  have hf := (particleKL_finite_iff hN hn h.mass hr.pos hr.mass hr.continuous.measurable hA).mpr
    h.entropy
  have hi := (particleKL_formula hN hn h.mass (ae_of_all _ hr.pos) hr.mass).1.mp hf
  have hp := withDensity_productDensity N (fun x => (hr.pos x).le) hr.continuous.measurable hr.mass
  have hz (x : Fin N → Cell d) : 0 < productDensity N r x := prod_pos fun _ _ => hr.pos _
  have hu := integral_productDensity N hr.mass
  unfold law density
  rw [← hp]
  exact ⟨finiteEntropyDensity_ratio hn (ae_of_all _ fun x => (hz x).le) h.mass hu
    (ae_of_all _ fun x hx => ((hz x).ne' hx).elim) hi,
    normalizedEntropy_ratio_eq (ae_of_all _ fun x => (hz x).le) hu
      (ae_of_all _ fun x hx => ((hz x).ne' hx).elim)⟩

end ParticleSection
end JabinWang
