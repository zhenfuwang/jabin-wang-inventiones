import JabinWang.JFA.TileIntegral
import JabinWang.JFA.WeakRule

/-!
# Endpoint and space-time integrals of periodized tests

Only the weight needs to be periodic. The test itself lives on the
covering space and is compactly supported in the position variable.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C : TorusCell V} {R τ T M : ℝ} {A : Finset V} {ψ : Point V → ℝ}
    {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]

variable {q : ℝ → Phase V → ℝ} (u : Periods C R A)
    (hp : C.Periodic (Function.uncurry q))
include u hp

theorem Periods.weighted (s : ℝ)
    (hi : Integrable (fun z => q s z * ψ (s,z)) (dx.prod dv))
    (hf : ∀ w, ψ w ≠ 0 → ‖w.2.1‖ ≤ R) :
    (∫ z, q s z * periodize A ψ (s,z) ∂C.phase dx dv) =
      ∫ z, q s z * ψ (s,z) ∂dx.prod dv := by
  refine Eq.trans ?_ (u.integral hi (fun z hz => hf _ (right_ne_zero_of_mul hz)))
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [periodize]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : q s (z + (-a,0)) = q s z := by
    simpa only [Function.uncurry_apply_pair,Prod.mk_add_mk,add_zero] using
      hp (-a) (C.lattice.neg_mem (u.lattice _ ha)) (s,z)
  simp only [Prod.mk_add_mk,add_zero,he]

theorem Periods.pairing_eq (dx dv : Measure V) [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
    (hc : Continuous (Function.uncurry q)) (hn : ∀ t z, 0 ≤ q t z)
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hb : ∀ w ∈ tsupport ψ, ‖w.2.1‖ ≤ R) (s : ℝ) :
    pairing (C.phase dx dv) q (periodize A ψ) s = pairing (dx.prod dv) q ψ s := by
  have hq : Continuous (q s) := hc.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun z => q s z * ψ (s,z)) (dx.prod dv) :=
    (hq.mul (hd.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (slice_compact hs s).mul_left
  rw [pairing,pairing,laws,laws,
    density_integral hq.measurable (ae_of_all _ (hn s)),density_integral hq.measurable
      (ae_of_all _ (hn s))]
  exact u.weighted hp s hi fun w hw => hb w (subset_tsupport _ hw)

theorem Periods.flow_eq (hc : Continuous (Function.uncurry q)) (hn : ∀ t z, 0 ≤ q t z)
    (hi : Integrable (fun w => q w.1 w.2 * ψ w) (cylinder (dx.prod dv) T))
    (hj : Integrable (fun w => q w.1 w.2 * periodize A ψ w) (cylinder (C.phase dx dv) T))
    (hb : ∀ w, ψ w ≠ 0 → ‖w.2.1‖ ≤ R) :
    (∫ w, periodize A ψ w ∂flow (C.phase dx dv) q T) =
      ∫ w, ψ w ∂flow (dx.prod dv) q T := by
  rw [flow,flow,density_integral hc.measurable (ae_of_all _ fun _ => hn _ _),
    density_integral hc.measurable (ae_of_all _ fun _ => hn _ _)]
  refine (integral_prod _ hj).trans (Eq.trans ?_ (integral_prod _ hi).symm)
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with s hs
  exact u.weighted hp s hs hb


end
end JabinWang.JFA.TorusCell
