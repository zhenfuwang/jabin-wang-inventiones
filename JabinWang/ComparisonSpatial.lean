import JabinWang.ComparisonProfile
import JabinWang.ComparisonSlab

/-!
# A spatial reduction uniform over smooth comparison profiles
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

open FirstOrder

private theorem power (h : Profile r c G) (W U) (a) :
    ∃ L, CellLp (fun x => hessianSum (fields W U r a) x ^ 2) L := by
  let P := fields W U r a
  have hh (k) : PeriodicTest (P.hess k) := ((h.slice a).partial _).partial _
  have hm : Measurable (fun x => hessianSum P x ^ 2) :=
    (Finset.measurable_sum _ fun k _ => (hh k).1.continuous.measurable.abs).pow_const _
  obtain ⟨B, _, hb⟩ := PeriodicTest.family_bound hh
  have ht : MemLp (fun x => hessianSum P x ^ 2) ∞ (torusVolume d) := by
    refine memLp_top_of_bound hm.aestronglyMeasurable ((((d*d : ℕ) : ℝ) * B) ^ 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hessianSum_nonneg _ _)
      ((Finset.sum_le_sum fun k _ => hb k x).trans_eq (by simp)) _
  refine ⟨_, hm, ?_, ht.mono_exponent le_top, le_rfl⟩
  intro b x
  exact congrArg (· ^ 2) (Finset.sum_congr rfl fun k _ => congrArg abs ((hh k).2 b x))

theorem spatial_data (h : Profile r c G) (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hsol : ParticleTestingData q w e F t) :
    ∀ᵐ a ∂volume.restrict (Icc 0 t), Slice (fields W U r a) (r a) c G ∧
      PairMatrix (fields W U r a) K ∧ ScoredLaw (particleSlice q a) (densityScore q w) e := by
  let P := fields W U r
  obtain ⟨M, _, hs⟩ := h.slab W U t
  have hb := hk.bounds hs (fun _ => rfl) (fun _ => rfl)
  have hscore := scored_slices hsol.measurable hsol.nonneg hsol.mass
    (fisherGradient_of_joint hsol.measurable hsol.nonneg hsol.mass he hsol.fisher
      hsol.gradient) hsol.gradient
  filter_upwards [hs.spatial, hb.column, hscore]
    with a ha hcol hsc
  have hmat : PairMatrix (P a) K := by
    refine ⟨fun k => ⟨W (row k) (col k), hk.matrix_meas _ _, hk.matrix_per _ _,
      hk.matrix_bound _ _, hk.matrix_zero _ _, rfl⟩, hcol⟩
  have hslice : Slice (P a) (r a) c G :=
    ⟨(h.slice a).1.continuous, h.positive, h.lower a, h.mass a, h.gradient a,
      ⟨M, ha⟩, h.power W U a⟩
  exact ⟨hslice, hmat, hsc⟩

/-- The Hessian norm needed in the proof has no role in the growth
constant. In particular it can diverge along a smoothing sequence. -/
theorem reduction (h : Profile r c G) (hN : 0 < N) (hβ : 0 < β)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K) (hK : 0 ≤ K)
    (hsol : ParticleTestingData q w e F t) :
    ∀ᵐ a ∂volume.restrict (Icc 0 t), SpatialEstimate (torusVolume d) q r (densityScore q w)
      e (fields W U r) β K (cost d β (G / c)) a := by
  filter_upwards [h.spatial_data he hk hsol, ae_restrict_mem measurableSet_Icc]
    with a ha hat
  obtain ⟨hslice, hmat, hsc⟩ := ha
  intro B hB hend hi
  exact hslice.spatial_bound hmat (h.bounds hk a) h.nonneg he hN hβ hK
    hsol.measurable.of_uncurry_left (hsol.nonneg a) (hsol.mass a hat) hsc hend hi hB

end Profile

end RoughReference

end JabinWang
