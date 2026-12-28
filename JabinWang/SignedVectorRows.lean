import JabinWang.SignedMatrixRows

/-!
# A pure score fluctuation for the divergence potential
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
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A C J : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

variable {k : Fin (d*d)}

open InteractionFields

/-- No scalar pair remains when the entire velocity is the chosen
potential of its own divergence. -/
theorem ParticleSection.signed_vector (h : ParticleSection ρ u e s)
    (hr : RelativeFlow.State r g c G) (he : Orthonormal ℝ e) (hk : KernelSplit κ 0 U K) :
    signedInteraction (particleSlice ρ s) κ r g =
      scoreFluctuation (law r) (density ρ s r) (fun i x => sliceResidual u e r g i (s,x))
        (fun j _ => e j) (fun j x y => U j (x-y)) := by
  haveI := hr.probability
  haveI := h.probability
  have hm (j) : Measurable (Function.uncurry fun x y => U j (x-y)) :=
    (hk.vector_meas j).comp (measurable_fst.sub measurable_snd)
  have hb (j x y) := hk.vector_bound j (x-y)
  have hT (i j) := (h.scored.observed_top (hr.score_obs j).measurable
    (hr.score_bound j) i).integrable le_top
  let a := fun (i : Fin N) (j : Fin d) z =>
    component u e i j z - RelativeFlow.score r g j (z.2 i)
  rw [h.scored.transfer hk hr,h.score_expansion hr (V := fun j x y => U j (x-y))
    (A := fun j _ => e j) (a := a) hm hb (sliceResidual_inner he)
    (fun i j => ((h.scored.position i).integrable j).sub (hT i j))]
  simp [reverseEntry,columnEntry,fluct,empiricalRowMean,rowFluctuation,a]

noncomputable def vectorScoreCost (d : ℕ) (β B : ℝ) : ℝ :=
  16 * Real.exp 1 ^ 2 * (d : ℝ) / β * B ^ 2

theorem ParticleSection.vector_estimate (h : ParticleSection ρ u e s)
    (hr : RelativeFlow.State r g c G) (hN : 0 < N) (hβ : 0 < β)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ 0 U K)
    (hB : 0 ≤ B) (hb : ∀ j x, |U j x| ≤ B) :
    |signedInteraction (particleSlice ρ s) κ r g| ≤
      β / 4 * sliceFisher ρ u e r g s +
      vectorScoreCost d β B * (particleEntropy (torusVolume d) (ρ s) r + 1/N) := by
  haveI := hr.probability
  let P : InteractionSplit (law r) :=
    ⟨d,fun j x y => U j (x-y),B,1/β,(fun _ _ => 0),(fun _ => 0),0,
      fun j => (hk.vector_meas j).comp (measurable_fst.sub measurable_snd),
      hB,fun j x y => hb j (x-y),by positivity,measurable_const,
      by simp [DoubleCentered],fun _ => le_rfl,ae_of_all _ fun _ _ => by simp,
      LpGrowth.of_bound measurable_const le_rfl (by simp),le_rfl⟩
  have hcst : P.coefficient = vectorScoreCost d β B := by
    simp only [InteractionSplit.coefficient,P,vectorScoreCost]
    ring
  rw [← hcst,h.signed_vector hr he hk]
  exact h.estimate hr hN hβ P (fun j _ => e j) zero_le_one rfl
    (fun _ v => by simpa using vector_projection_le he v)
    (le_add_of_nonneg_right (abs_nonneg _))
end JabinWang
