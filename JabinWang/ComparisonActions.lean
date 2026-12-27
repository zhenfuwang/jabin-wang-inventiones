import JabinWang.ComparisonCenter

/-!
# Distributional divergence pairings for comparison profiles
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

namespace Profile

/-- The kernel actions use only the two potentials. Recover them for
the exact classical derivatives after applying the Sobolev pairing
theorem with its own bounded representatives. -/
theorem actions (h : Profile r c G) (ht : 0 < t) (hs : s ∈ Icc 0 t)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x)
    (hn : ∀ a ∈ Icc 0 t, (∫ x, q a x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) q s))
    (hsc : CoordinateScore (particleLaw (Measure.pi fun _ => torusVolume d) q s) u e) :
    let P := fields W U r
    let R := velocityData W U r e F f
    KernelActions (torusVolume d) q r u e P (materialEquation P e R) s
      (empiricalDivergence q u e P s) := by
  intro P R
  obtain ⟨M, Q, _, hv⟩ := h.representative ht W U e F f
  have hD : 0 ≤ divergenceSize f := ENNReal.toReal_nonneg
  have hf : Measurable (Function.uncurry R.divF) :=
    (measurable_const.max (measurable_const.min
      hF.distributional.externalField.div_measurable)).comp measurable_snd
  have hb : ∀ a ∈ Icc 0 t, ∀ x, |R.divF a x| ≤ divergenceSize f :=
    fun _ _ => boundedDiv_bound f hD
  have ha := hv.kernelActions_of_integrable ht hs h.positive he (h.time_integrable t)
    (materialEquation P e R).dt 0 hk (fun _ => rfl) (fun _ => rfl)
    (ae_of_all _ fun _ => rfl) hf hb hm hp hn hu hsc (fun _ => MemLp.zero')
  have hu' (a) : (Q a).U = (P a).U := hv.fields.vector a
  have hv' (a) : (Q a).V = (P a).V := hv.fields.matrix a
  have hemp : empiricalPotential (N := N) e Q = empiricalPotential e P := by
    funext i z
    simp only [empiricalPotential, hu']
  have hmean : meanPotential (N := N) (torusVolume d) r Q e =
      meanPotential (torusVolume d) r P e := by
    funext i z
    simp only [meanPotential, hu']
  have hmat : matrixFluctuation (N := N) (torusVolume d) r Q =
      matrixFluctuation (torusVolume d) r P := by
    funext i k z
    simp only [matrixFluctuation, hv']
  refine ⟨?_, ?_, ha.drift, ?_, ha.external, ha.convolution, ?_, ?_⟩
  · rw [← hemp]
    exact ha.empirical
  · rw [← hmean]
    exact ha.mean
  · rw [← hmat]
    exact ha.matrix
  · rw [← hemp]
    exact ha.empirical_div
  · rw [← hmean]
    exact ha.mean_div

end Profile

end RoughReference

end JabinWang
