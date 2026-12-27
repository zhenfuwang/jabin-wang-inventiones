import JabinWang.InviscidOddLog
import JabinWang.InviscidSlopeMoment
import JabinWang.InviscidSlopeLift
import JabinWang.InviscidSlopeSlice

/-!
# The two roles of the space-time score for an odd kernel

The original moment constant enters the entropy estimate on each
slice. The larger constant controlling the density before division is
only used for convergence of the weak test.
-/

namespace JabinWang.Inviscid
open MeasureTheory FirstOrder Set

variable {d : ℕ} {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
  {p : ℝ × Cell d → ℝ} {r : ℝ → Cell d → ℝ} {A B C c M L t : ℝ}

theorem SelectedDensity.odd_moments (h : SelectedDensity r p t c B C) (hC : 0 ≤ C)
    (hc : 0 < c) (hL : 0 ≤ L) (hM : 0 ≤ M) (hs : ∀ᵐ u ∂volume, ScoreMoment p M u)
    (ho : OddVelocity K A) (hb : ∀ x, |D x| ≤ L) :
    MomentPath K D (Function.curry p) (selectedScore p) A L M t := by
  have hr := (h.positive hc hC).canonical
  refine ⟨(hr.toRegularDensity.score hc t).measurable, ?_⟩
  filter_upwards [ae_restrict_of_ae hs] with q hq
  exact ⟨hr.toRegularDensity.score_slice hc (h.mass q), ho.nonneg, hL, hM, hb,
    Or.inr ⟨ho,hq.2⟩⟩

theorem SelectedDensity.odd_slope (h : SelectedDensity r p t c B C) (hC : 0 ≤ C)
    (hc : 0 < c) (hM : 0 ≤ M) (hs : ∀ᵐ u ∂volume, ScoreMoment p M u) :
    ∃ v, HasLocalExpMoment v ∧ DensitySlope p (canonicalGrad (Function.curry p)) v c C := by
  have hr := (h.positive hc hC).canonical
  have hp (q j) (b : Fin d → ℤ) : Function.Periodic (selectedScore p q j)
      (fun k => (b k : ℝ)) := by
    intro x
    unfold selectedScore quotientGradient
    rw [(hr.slices q).periodic_grad j b x]
    exact congrArg (_ / ·) (h.periodic q b x)
  obtain ⟨ha,hu⟩ := slopeSize_moment (g := selectedScore p) (r := Function.curry p)
    (hr.toRegularDensity.score hc t).measurable hp (hs.mono fun _ hx => hx.1)
    hM hc (fun q x => h.lower (q,x)) (hs.mono fun _ hx => hx.2)
  exact hr.density_slope hC h.spatial ha hu

end JabinWang.Inviscid
