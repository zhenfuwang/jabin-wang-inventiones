import JabinWang.MovingObservables

/-!
# Passing a scalar balance to all essential clusters

Only the scalar primitive needs a limit at the last time. The argument
also applies to a nonsmooth observable, such as the logarithm of a
positive continuous product density.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {v r : ℝ → Cell d → ℝ} {B : ℝ → ℝ} {t s c : ℝ}

theorem ClosedTraces.observed_balance (h : ClosedTraces ρ q v t B) (ht : 0 ≤ t)
    {φ : ℝ × (Fin N → Cell d) → ℝ}
    (hc : ContinuousOn φ (Icc 0 t ×ˢ univ))
    (hb : ∀ u ∈ Icc 0 t, BoundedObservable (fun x => φ (u, x)))
    {f : ℝ × (Fin N → Cell d) → ℝ}
    (hi : Integrable f (particleLaw (Measure.pi fun _ => torusVolume d) q t))
    (ha : ∀ᵐ u ∂volume.restrict (Icc 0 t), particlePairing q φ u - particlePairing q φ 0 =
      ∫ z, f z ∂particleLaw (Measure.pi fun _ => torusVolume d) q u) :
    IntegralBalance (particlePairing q φ) (particlePairing q f) t := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  refine ⟨(particleLaw_integral ht h.measurable h.nonneg hi).2, ?_⟩
  intro s hs
  have hm : ContinuousOn (fun u => ∫ z, f z ∂particleLaw m q u) (Icc 0 t) :=
    continuousOn_particleLaw_integral ht h.measurable h.nonneg hi
  obtain ⟨l, hl, hle, hlim⟩ := h.essential hs
  have he := hle.trans (traceFilter_le t s)
  have ht' : ∀ᶠ u in l, u ∈ Icc 0 t := he self_mem_nhdsWithin
  have hp (ψ) (hψ : BoundedObservable ψ) :=
    hlim ψ hψ.measurable hψ.bounded
  have hx : Tendsto (particlePairing q φ) l (𝓝 (particlePairing q φ s)) := by
    refine tendsto_moving_pairing (p := q s) (φ := φ) hs he
      (ht'.mono fun u hu => ⟨ae_of_all _ (h.nonneg u), h.mass u hu⟩) hc hb ?_
    refine (hp _ (hb s hs)).congr' ?_
    filter_upwards [h.agree.filter_mono (hle.trans inf_le_right)] with u hu
    exact integral_congr_ae (hu.symm.mul (ae_eq_refl _))
  have heq := tendsto_nhds_unique_of_eventuallyEq (hx.sub_const (particlePairing q φ 0))
    ((hm s hs).tendsto.mono_left he) (ha.filter_mono (hle.trans inf_le_right))
  exact heq.trans (particleLaw_integral hs.1 h.measurable h.nonneg
    (hi.mono_measure (particleLaw_mono m q hs.2))).1

/-- The logarithm of a product law is a bounded test on each time slice. -/
theorem TraceReference.log_product_bounded (h : TraceReference v t c) (hs : s ∈ Icc 0 t) :
    BoundedObservable (fun x => Real.log (productDensity N (v s) x)) := by
  obtain ⟨C, hC⟩ := h.logBound
  refine ⟨(measurable_productDensity N (h.measurable hs)).log, N * C, fun x => ?_⟩
  rw [← Real.norm_eq_abs, log_productDensity (fun i => h.pos hs (x i))]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hC s hs (x i)).trans_eq (by simp))

theorem TraceReference.log_product_continuous (h : TraceReference v t c) :
    ContinuousOn (fun z : ℝ × (Fin N → Cell d) => Real.log (productDensity N (v z.1) z.2))
      (Icc 0 t ×ˢ univ) := by
  refine ContinuousOn.log ?_ (fun z hz => (h.prod_pos hz.1 z.2).ne')
  unfold productDensity
  refine continuousOn_finset_prod _ fun i _ => ?_
  have hi : Continuous (timePosition (X := Cell d) i) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  exact h.continuous.comp hi.continuousOn (fun _ hz => ⟨hz.1, trivial⟩)

end JabinWang
