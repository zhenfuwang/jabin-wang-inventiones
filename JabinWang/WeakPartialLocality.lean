import JabinWang.MeasurablePartials

/-!
# Locality of weak partial derivatives

The chosen partial derivative obtained by mollification depends
only on the germ of the function. Almost everywhere the derivative
of each locally integrable representative agrees with that choice.
-/

namespace JabinWang
open MeasureTheory Filter Metric Topology

variable {d : ℕ} {u v a b : Cell d → ℝ} {z x : Cell d}

theorem partialVersion_local (he : u =ᶠ[𝓝 x] v) (z : Cell d) :
    partialVersion (fun _ => u) z 0 x = partialVersion (fun _ => v) z 0 x := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp he
  apply limsup_congr
  filter_upwards [(smallBump_tendsto (Cell d)).eventually (gt_mem_nhds hε)] with n hn
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : dist y x < ε
  · rw [show u y = v y from hb (mem_ball.mpr hy)]
  have hz : x-y ∉ tsupport ((smallBump (Cell d) n).normed volume) := by
    rw [ContDiffBump.tsupport_normed_eq, mem_closedBall_zero_iff, ← dist_eq_norm_sub, dist_comm]
    exact fun h => hy (h.trans_lt hn)
  rw [fderiv_of_notMem_tsupport ℝ hz]
  simp

theorem WeakPartial.local_ae (hu : WeakPartial volume u a z) (hv : WeakPartial volume v b z)
    (hi : LocallyIntegrable u volume) (hj : LocallyIntegrable v volume)
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) :
    ∀ᵐ x ∂volume, u =ᶠ[𝓝 x] v → a x = b x := by
  filter_upwards [hu.partialVersion_eq (F := fun _ => u) (s := 0) hi ha,
    hv.partialVersion_eq (F := fun _ => v) (s := 0) hj hb] with x hx hy
  exact fun he => hx.symm.trans ((partialVersion_local he z).trans hy)

end JabinWang
