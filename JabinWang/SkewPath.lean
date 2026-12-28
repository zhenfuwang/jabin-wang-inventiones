import JabinWang.SkewMoving
import JabinWang.ComparisonCentering
import JabinWang.ComparisonSmooth

/-!
# Local comparison paths for the skew particle equation
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

variable {l : ℝ × Cell d → ℝ}

open RoughReference FirstOrder
variable {M L ξ₀ C₀ R₀ : ℝ}

/-- The full skew velocity enters this data only through the integrated
particle equations. All remaining estimates are common to both systems. -/
structure Path (A : Potential d) (q : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (τ t : ℝ) : Prop extends Slab q w e F f κ W U τ t where
  equation : ∀ s ∈ Icc 0 t, EquationAt A q w e F κ τ s

theorem Selected.path (hN : 0 < N) (ht : t ∈ Ioo 0 T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T) :
    Path A q w e F f κ (kernelMatrix hk hd) (kernelVector hk hd) τ t := by
  have hT := ht.1.trans ht.2
  have he := e.orthonormal
  have hn := norm_le_sum_abs_inner_of_expansion he fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm
  have hs := kernelSplit_chosen hk hd
  have ha := h.prepared.testing
  have hsub : Icc 0 t ⊆ Icc 0 T := Set.Icc_subset_Icc_right ht.2.le
  have hu : ParticleTestingData q w e F t := by
    refine ⟨ha.measurable,ha.nonneg,fun a h => ha.mass a (hsub h),
      ae_restrict_of_ae_restrict_of_subset hsub ha.gradient,
      ae_restrict_of_ae_restrict_of_subset hsub ha.fisher,?_⟩
    exact fun φ hφ η hη => ha.current.restrict ht.1.le ht.2 φ hφ η hη.smooth hη.terminal
  obtain ⟨_,htr⟩ := h.traces
  have hdef := (h.absolute_balance hN hT hτ he hk hd hF).defect
  exact ⟨⟨hN,ht.1,hτ,he,hn,hs,hF,hu,⟨ρ,htr.localLimit t ht⟩,
    fun _ ha => h.finiteAt hτ he hs hF (hsub ha),
    hdef.initial,fun a ha => hdef.nonneg a (hsub ha),hdef.usc.mono hsub⟩,
    fun _ ha => h.equation_before hT he hn hs hF.measurable ⟨ha.1,ha.2.trans_lt ht.2⟩⟩

/-- The extra contribution to the logarithmic test, before cancellation
against the reference flux. -/
def correction (A : Potential d) (w : Fin N → SpaceTime N d → E)
    (e : Fin d → E) (r : ℝ → Cell d → ℝ) :=
  gradientAction w e (A.flux 0 (testGradient (fun z => Real.log (r z.1 z.2))))

end Skew

end

end JabinWang
