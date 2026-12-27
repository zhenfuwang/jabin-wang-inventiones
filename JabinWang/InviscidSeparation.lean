import JabinWang.InviscidHeatLimit
import JabinWang.TorusMollifier

/-!
# Separation by smooth periodic tests at zero viscosity

Periodizing an integrable function on the cell and convolving it with
periodic translates of a bump recovers the function almost everywhere.
This identifies the time derivative when the weak spatial flux vanishes.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ} {k : Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {a b : ℝ × Cell d → ℝ} {σ C t : ℝ}

theorem zero_of_periodic_tests (hi : Integrable k (torusVolume d))
    (h : ∀ ψ, PeriodicTest ψ → (∫ x, k x * ψ x ∂torusVolume d) = 0) :
    k =ᵐ[torusVolume d] 0 := by
  let f := k ∘ fracCell
  have hp (b : Fin d → ℤ) : Function.Periodic f (fun j => (b j : ℝ)) :=
    fun x => congrArg k (fracCell_periodic b x)
  have he : f =ᵐ[torusVolume d] k := fracCell_ae.mono fun _ hx => congrArg k hx
  have hf := hi.congr he.symm
  have ha : torusVolume d ≪ volume := Measure.absolutelyContinuous_restrict
  filter_upwards [he, ha.ae_le (smoothSeq_ae (periodic_locallyIntegrable hp hf))] with x hx hs
  have hz (n) : smoothSeq volume f n x = 0 := by
    rw [smoothSeq_eq_torus hf hp]
    have ht : PeriodicTest (fun y => torusMollifier d n (y - x)) := by
      simpa only [sub_eq_add_neg] using (torusMollifier_test d n).shift (-x)
    refine Eq.trans ?_ (h _ ht)
    exact integral_congr_ae (he.mono fun y hy => congrArg (· * torusMollifier d n (y - x)) hy)
  exact hx.symm.trans (tendsto_nhds_unique_of_eventuallyEq hs tendsto_const_nhds
    (Eventually.of_forall hz))

theorem WeakHeat.of_path (ha : Measurable a) (hb : Measurable b)
    (h : DivergencePath (fun q j x => σ * g q j x) (fun z => a z - b z) (|σ| * C) t) :
    WeakHeat σ g a b C t := by
  refine ⟨h, fun hz => ?_⟩
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ha hb)).mpr ?_
  filter_upwards [h.slices] with q hq
  have he := zero_of_periodic_tests hq.integrable (fun ψ hψ => by
    rw [hq.parts ψ hψ]
    simp [hz])
  filter_upwards [he] with x hx
  exact sub_eq_zero.mp hx

end JabinWang.Inviscid
