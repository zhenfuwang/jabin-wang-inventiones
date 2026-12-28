import JabinWang.SkewTerminal
import JabinWang.PotentialCurrent

/-!
# Continuity and uniqueness of selected traces when the ordinary current is integrable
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

theorem Selected.identify (h : Selected A ρ q w e F f κ τ T)
    {v : ℝ → Config N d → ℝ} (hv : JointLimit ρ v T) (hs : s ∈ Icc 0 T) :
    q s =ᵐ[base N d] v s := by
  obtain ⟨_,htr⟩ := h.traces
  exact htr.eq_of_limit hs hv.measurable.of_uncurry_left (hv.nonneg s) (hv.mass s hs)
    (fun ψ hψ => hv.limit s hs ψ hψ.1.continuous.measurable hψ.2.2)

theorem Selected.closed_of_current (hT : 0 < T) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : KernelSplit κ W U K) (hF : StronglyMeasurable F)
    (h : Selected A ρ q w e F f κ τ T) (hi : ParticleCurrent ρ F T) :
    JointLimit ρ q T ∧ ∀ s ∈ Icc 0 T, EquationAt A q w e F κ τ s := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  exact ⟨h.jointLimit_of_current hT e.orthonormal hn hk hF hi,
    fun s hs => (h.equation_iff_current hT e hk hF hs).mpr
      (fun i => (hi i).mono_measure (particleLaw_mono _ _ hs.2))⟩

/-- A sufficient condition involving only the ordinary velocity. The skew
coefficient can be any bounded measurable periodic potential. -/
theorem Selected.closed_of_absolute (hT : 0 < T) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T) (ha : AbsolutePotential (fun x => ‖F x‖)) :
    JointLimit ρ q T ∧ ∀ s ∈ Icc 0 T, EquationAt A q w e F κ τ s :=
  h.closed_of_current hT e hk hF.measurable ((h.version.current_iff le_rfl).mpr
    (h.prepared.testing.current_of_absolute e hT.le h.prepared.fisher hF ha))

end Skew

end

end JabinWang
