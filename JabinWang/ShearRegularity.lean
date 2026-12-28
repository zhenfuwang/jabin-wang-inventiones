import JabinWang.ShearInviscidBound
import JabinWang.ShearCurvatureTest
import JabinWang.SmoothReference

/-!
# Regularity tests for the discussion in Remarks 1 and 2
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

open FlowEnergy Inviscid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {u : ℝ × Cell d → ℝ}
  {P : Fin d → Cell d → ℝ} {F : Cell d → E}

/-- The same constant controls all finite and infinite Sobolev exponents
of the smooth initial density, independently of the speed profile. -/
theorem datum_bounds (i : Fin d) (a : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ≥0∞, TorusSobolevAt (datum i a) p M := by
  have h := datum_test i a
  obtain ⟨M,hM,hs⟩ := SmoothReference.sobolev_of_slices (r := fun _ => datum i a) 1
    (h.1.comp contDiff_snd) (fun _ => h)
  obtain ⟨t,hx,ht⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hs)).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr zero_lt_one)
  exact ⟨M,hM,hx (Ioo_subset_Icc_self ht)⟩

/-- The single exponent used to obtain a continuous representative already
yields an obstruction. Neither a Hessian rate nor all exponents are needed. -/
theorem Profile.mem_of_data (hf : Profile i f) (hT : 0 < T) (ha : 0 < a)
    (hr : TorusReferenceData r T c) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (h : CompactFluxEquation κ (shear i e f) r e σ T)
    (h0 : r 0 =ᵐ[torusVolume d] datum i a) :
    MemLp f ((d + 1 : ℕ) : ℝ≥0∞) (torusVolume d) := by
  obtain ⟨G,hw⟩ := SingularFlow.first_order hr
  obtain ⟨M,hM,hs⟩ := hr.spatial
  have hp : 1 < ((d + 1 : ℕ) : ℝ) := by
    have := Fin.pos i
    exact_mod_cast (show 1 < d + 1 by omega)
  have hu : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      TorusSobolevAt (r t) (ENNReal.ofReal ((d + 1 : ℕ) : ℝ)) M := by
    rw [ENNReal.ofReal_natCast]
    have hl {g : Cell d → ℝ} (hg : CellLp g M) : CellLpAt g ((d + 1 : ℕ) : ℝ≥0∞) M :=
      ⟨hg.measurable,hg.periodic,hg.mem,hg.bound⟩
    filter_upwards [hs] with t ht
    obtain ⟨hv,D,H,hD,hH⟩ := ht
    exact ⟨hl hv,D,H,fun j => ⟨hl (hD j).1,(hD j).2⟩,
      fun j => ⟨hl (hH j).1,(hH j).2⟩⟩
  simpa only [ENNReal.ofReal_natCast] using hf.mem_of_second hT ha hw he hk hd h h0 hp hM hu

end ShearRegularity

end JabinWang
