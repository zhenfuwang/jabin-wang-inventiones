import JabinWang.InviscidSlopeWeight
import JabinWang.InviscidSmoothSlope
import JabinWang.InviscidDensitySlope
import JabinWang.InviscidLogTest

/-!
# The logarithmic test for singular odd velocities

A spatial slope with an exponential moment controls the two passages
to the limit. Only the symmetrized sum is integrated against the
particle law, even if the separate orientations have infinite mass.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter
open scoped Topology

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {K : Fin d → Cell d → ℝ}
  {p a : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {t A B C c : ℝ}

theorem OddVelocity.log_limit (hk : OddVelocity K A) (hm : ∀ j, Measurable (K j))
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : HasLocalExpMoment a) (hslope : DensitySlope p g a c C) (he : EntropyWeight ρ t) :
    LogPairLimit ρ K p g t := by
  have hav (h) (hh : 0 < h) : SlopeControl (averageScore h p g) (timeAverage h a) :=
    (hslope.average hp hc hC ha hh).score (hp.average hh) hc
  constructor
  · intro s hs h hh _
    have hu := (hp.averaged_test hh.1).log hc (hp.average hh.1).lower
    have hv := ha.timeAverage hh.1
    exact hk.pair_limit hm (hu.gradients s) ((hav h hh.1).smooth hv.locallyIntegrable hu)
      (hav h hh.1) ((he.prefix hs.2.le).smooth hv)
  · intro s hs
    obtain ⟨hh,ht⟩ := averageScale_spec hs.2
    exact hk.pair_limit hm (hp.score_limit hc (fun n => (hh n).1.1) ht s)
      (fun n => hav _ (hh n).1.1) (hslope.score hp hc)
      ((he.prefix hs.2.le).average ha (fun n => (hh n).1) (ht.mono_right nhdsWithin_le_nhds))

end JabinWang.Inviscid
