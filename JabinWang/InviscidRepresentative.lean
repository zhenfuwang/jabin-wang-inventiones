import JabinWang.InviscidFluxIntegrability
import JabinWang.SobolevDensity

/-!
# A continuous representative from the first order hypotheses

Periodizing smooth compactly supported spatial tests converts the
torus equation into scalar time balances on the cover. Uniform
spatial Lipschitz bounds give joint continuity. The extension freezes
the two endpoint values outside the original time interval.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℝ → Cell d → ℝ} {e : Fin d → E} {F : Cell d → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {t c B C σ : ℝ}

theorem transfer_time_balance {p v A : ℝ → ℝ} (ht : 0 ≤ t) (h : WeakTimeBalance p A t)
    (hi : v 0 = p 0) (he : v =ᵐ[volume.restrict (Icc 0 t)] p) : WeakTimeBalance v A t := by
  obtain ⟨hp, w, hw, ha, hs⟩ := h
  refine ⟨?_, w, hw, ha, fun η hη hz => ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hp ⊢
    exact hp.integrable.congr he.symm
  · refine Eq.trans ?_ (hs η hη hz)
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [he] with s hq
    rw [hq, hi]

structure SelectedDensity (r : ℝ → Cell d → ℝ) (p : ℝ × Cell d → ℝ)
    (t c B C : ℝ) : Prop where
  continuous : Continuous p
  periodic : ∀ q, ∀ b : Fin d → ℤ, Function.Periodic (fun x => p (q,x)) (fun j => (b j : ℝ))
  lower : ∀ z, c ≤ p z
  bounded : ∀ z, ‖p z‖ ≤ B
  mass : ∀ q, (∫ x, p (q,x) ∂torusVolume d) = 1
  spatial : ∀ q x y, dist (p (q,x)) (p (q,y)) ≤ C * dist x y
  initial : (fun x => p (0,x)) =ᵐ[volume] r 0
  agree : ∀ᵐ q ∂volume.restrict (Icc 0 t), (fun x => p (q,x)) =ᵐ[volume] r q

namespace W1Reference

theorem on_cover (h : W1Reference r t c B C) (ht : 0 ≤ t) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (heq : FunctionFluxEquation K F r e σ t) : SpatialTestBalance r t := by
  intro ψ hψ hs
  have hu := periodized_smooth hψ hs
  have hi := h.pairing ht hu
  have hw := h.flux ht he hF hk hu σ
  have hb := interior_time_balance (function_flux_balance heq hu hi) ht hi hw
  refine ⟨_, transfer_time_balance ht hb
    (periodized_pairing hψ hs _ h.periodic (integrable_of_integral_eq_one h.initial)) ?_⟩
  filter_upwards [h.spatial] with q hq
  exact periodized_pairing hψ hs _ hq.periodic hq.integrable

/-- Selection uses only the spatial test balances and conservation of mass.
It applies equally to integrable and distributional interactions. -/
theorem select_of_balance (h : W1Reference r t c B C) (ht : 0 < t)
    (hw : SpatialTestBalance r t)
    (hmass : ∀ᵐ q ∂volume.restrict (Icc 0 t), (∫ x, r q x ∂torusVolume d) = 1) :
    ∃ p, SelectedDensity r p t c B (d * C) := by
  have hi := periodic_locallyIntegrable h.periodic (integrable_of_integral_eq_one h.initial)
  have hl : ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume, c ≤ r q x := by
    filter_upwards [h.lower, h.spatial] with q hq hs
    exact periodic_ae_of_cell (p := fun a => c ≤ a) hs.periodic hq
  have hL := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h.gradient_nonneg
  obtain ⟨v, hc, _, h0, ha, hd, hp, hm⟩ := hw.continuousDensity ht hi hL
    (h.spatial.mono fun _ hs => hs.lipschitz h.gradient_nonneg)
    (h.spatial.mono fun _ hs => hs.periodic) hl hmass
  let τ := fun s : ℝ => max 0 (min s t)
  have htau : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  have hq (s) : τ s ∈ Icc 0 t := ⟨le_max_left _ _, max_le ht.le (min_le_right _ _)⟩
  have hfix {s} (hs : s ∈ Icc 0 t) : τ s = s := by simp [τ, hs.1, hs.2]
  let p := fun z : ℝ × Cell d => v (τ z.1) z.2
  have hpc : Continuous p := hc.comp_continuous ((htau.comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨hq z.1, mem_univ _⟩)
  have hag : ∀ᵐ q ∂volume.restrict (Icc 0 t), (fun x => p (q,x)) =ᵐ[volume] r q := by
    filter_upwards [ha, ae_restrict_mem measurableSet_Icc] with q hv hs
    simpa only [p, hfix hs] using hv
  refine ⟨p, hpc, fun q => hp _ (hq q), fun z => (hm _ (hq z.1)).1 z.2, ?_,
    fun q => (hm _ (hq q)).2, fun q => hd _ (hq q), ?_, hag⟩
  · intro z
    have hx : Continuous (fun s => ‖p (s,z.2)‖) :=
      (hpc.comp (continuous_id.prodMk continuous_const)).norm
    have hu : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖p (s,z.2)‖ ≤ B := by
      filter_upwards [hag,h.spatial] with s hv hs
      have hy : Continuous (fun x => ‖p (s,x)‖) :=
        (hpc.comp (continuous_const.prodMk continuous_id)).norm
      have heq' : (fun x => max ‖p (s,x)‖ B) = fun _ => B := by
        refine Measure.eq_of_ae_eq (μ := volume) ?_ (hy.max continuous_const) continuous_const
        filter_upwards [hv,hs.cover] with x heq' hb
        rw [show p (s,x) = r s x from heq']
        exact max_eq_right hb
      exact max_eq_right_iff.mp (congrFun heq' z.2)
    have hv := le_of_ae_le_Icc ht hx.continuousOn.lowerSemicontinuousOn
      continuousOn_const hu _ (hq z.1)
    simpa only [p, hfix (hq z.1)] using hv
  · simpa only [p,hfix (left_mem_Icc.mpr ht.le)] using h0

theorem select (h : W1Reference r t c B C) (ht : 0 < t) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (heq : FunctionFluxEquation K F r e σ t) :
    ∃ p, SelectedDensity r p t c B (d * C) :=
  h.select_of_balance ht (h.on_cover ht.le he hF hk heq) (h.mass ht.le heq)

end W1Reference
end JabinWang.Inviscid
