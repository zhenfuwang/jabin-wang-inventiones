import JabinWang.Theorem1SobolevTimes
import JabinWang.UniformReference

/-!
# An exceptional terminal value in the input reference
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.SobolevTime

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {σ : ℝ}

/-- An admissible input for the weak formulation with a missing last slice. -/
noncomputable def input (d : ℕ) (T s : ℝ) (_ : Cell d) : ℝ := if s = T then 0 else 1

theorem good (d : ℕ) (T : ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), input d T s = (fun _ => 1) := by
  have h : ∀ᵐ s ∂volume, s ≠ T := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae h] with s hs
  exact funext fun _ => if_neg hs

theorem regular (d : ℕ) (hT : 0 < T) : TorusReference (input d T) T 1 := by
  refine ⟨Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const measurable_const, fun _ _ => rfl, by simp [input, hT.ne], ?_, ?_⟩
  · filter_upwards [good d T] with s hs
    rw [hs]
    exact ae_of_all _ fun _ => le_rfl
  · intro q hq
    obtain ⟨M, hM, h⟩ := (UniformReference.regular d T).spatial q hq
    refine ⟨M, hM, ?_⟩
    filter_upwards [good d T, h] with s hs h'
    rwa [hs]

theorem equation (hT : 0 < T) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F 0 e)
    (σ : ℝ) : CompactFluxEquation κ F (input d T) e σ T := by
  intro φ hm hp ht
  have h₀ : input d T 0 =ᵐ[volume] (fun _ => 1) :=
    ae_of_all _ fun _ => if_neg hT.ne
  exact FluxTestIdentity.congr hT.le h₀ ((good d T).mono fun _ hs => hs.eventuallyEq)
    (UniformReference.compact hT e hk hd hF σ φ hm hp ht)

/-- The weak input is zero at the terminal time. The selected value is
one everywhere and carries all Sobolev bounds up to this endpoint. -/
theorem restored (hT : 0 < T) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F 0 e)
    (σ : ℝ) :
    (∀ x, input d T T x = 0) ∧ ∃ v, ClosedSobolevReference (input d T) v T 1 ∧
      SpaceTimeFluxEquation κ F v e σ T ∧ ∀ x, v T x = 1 := by
  obtain ⟨v, hv, he⟩ := reference_sobolev_closed hT one_pos e.orthonormal hk hd hF
    (regular d hT) (equation hT e hk hd hF σ)
  have ha : ∀ᵐ t ∂volume.restrict (Icc 0 T), v t =ᵐ[volume] (fun _ => 1) := by
    filter_upwards [hv.agree, good d T] with t ht h'
    rwa [h'] at ht
  have h := hv.eq_of_continuous (r := fun _ _ => 1) hT continuousOn_const ha
  exact ⟨by simp [input], v, hv, he, fun x => congrFun (h (right_mem_Icc.mpr hT.le)) x⟩

end Checks.SobolevTime

end JabinWang
