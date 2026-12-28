import JabinWang.ComparisonSlab

/-!
# Local comparison data extracted from Definition 2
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

/-- Work strictly before the terminal time. The frequency of the
trigonometric tests used to obtain the external current is independent
of the comparison profile. -/
structure Path (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ) (τ t : ℝ) : Prop
    extends Slab q w e F f κ W U τ t where
  solution : UncenteredEntropySolution q w e F f W U τ t

namespace Path

theorem of_endpoint {T : ℝ} (hN : 0 < N) (ht : t ∈ Ioo 0 T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ τ T) :
    Path q w e F f κ (kernelMatrix hk hd) (kernelVector hk hd) τ t := by
  have hT := ht.1.trans ht.2
  have hi := h.version.initial_absolute.symm.trans_ne h0
  have he := e.orthonormal
  have hn := norm_le_sum_abs_inner_of_expansion he fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm
  have hs := kernelSplit_chosen hk hd
  have ha := (h.solution.interior hT hτ e hk hd hF.measurable hi).restrict
    ht.1.le ht.2 he hn hs hF.measurable
  have hu := (kernelEntropySolution_iff ht.1.le he hs).mp
    (ha.tested ht.1.le he hn hk hd hF.measurable)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
  obtain ⟨_, htr⟩ := h.traces
  have hdef := (h.absolute_balance hN hT hτ e hk hd hF h0).defect
  exact ⟨⟨hN, ht.1, hτ, he, hn, hs, hF, ha.interior.testing, ⟨ρ, htr.localLimit t ht⟩,
    fun a has => h.solution.finiteAt hi a (hsub has),
    hdef.initial, fun a has => hdef.nonneg a (hsub has), hdef.usc.mono hsub⟩, hu⟩

end Path

end RoughReference

end JabinWang
