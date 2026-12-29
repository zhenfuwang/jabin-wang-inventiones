import JabinWang.JFA.TorusWindow

/-!
# A uniform translation modulus for the localized lift

Transfer the estimate from almost every Sobolev time to every trace
by continuity of pairings against smooth compact tests.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

namespace Window
variable {χ : Phase V → ℝ} {s : Set V} {L : ℝ}
  (w : C.Window χ s L) (h : C.Strong dx dv K e q X S σ T δ θ)
include w h

theorem translation : ∃ A ≥ 0, ∀ t ∈ Icc 0 T,
    Translation (dx.prod dv) (fun z => q t z * χ z) A := by
  obtain ⟨k,hk,hb⟩ := C.strip_bound dx dv w.compact
  obtain ⟨B,hB,hg⟩ := h.mass
  have hL := w.nonneg
  let R := k*B + k*L
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨2*R,by positivity,fun t ht => translation_of_testVariation
    ((h.path.density t ht).measurable.mul w.smooth.continuous.measurable)
    (w.integrable h.toSobolev t ht) ?_⟩
  intro y ψ hd hs hu
  have hp := w.continuity h (ψ := fun z => ψ (z+y))
    (hd.comp (contDiff_id.add contDiff_const)) (hs.comp_homeomorph (Homeomorph.addRight _))
  refine le_of_ae_le_Icc h.positive
    ((hp.sub (w.continuity h hd hs)).norm.lowerSemicontinuousOn) continuousOn_const ?_ t ht
  filter_upwards [ae_restrict_mem measurableSet_Icc,hg,h.dxWeak,h.dvWeak] with r hr hi hx hv
  have hq := h.path.density r hr
  obtain ⟨hf,hf'⟩ := hb (q r) (h.periodic.slice r) hq.integrable
  have hnorm : (∫ z, ‖q r z‖ ∂C.phase dx dv) = 1 := by
    simp only [Real.norm_of_nonneg (hq.nonneg _),hq.mass]
  rw [hnorm,mul_one] at hf'
  have hdirection {G : Point V → V} (hG : C.Periodic G)
      (hiG : Integrable (fun z => G (r,z)) (C.phase dx dv))
      (hB' : (∫ z, ‖G (r,z)‖ ∂C.phase dx dv) ≤ B)
      (u : Phase V) (v : V) (hu' : ‖u‖ ≤ ‖y‖) (hv' : ‖v‖ ≤ ‖y‖)
      (hw : WeakPartial (dx.prod dv) (q r) (fun z => ⟪G (r,z),v⟫) u) :
      TestVariation (dx.prod dv) (fun z => q r z * χ z) u (R * ‖y‖) := by
    have hg' := hiG.inner_const (𝕜 := ℝ) v
    obtain ⟨hi',hb'⟩ := hb (fun z => ⟪G (r,z),v⟫)
      (fun a ha z => congrArg (fun b => ⟪b,v⟫) (hG.slice r a ha z)) hg'
    have hz (z) (hz : z ∉ s ×ˢ (univ : Set V)) :
        χ z = 0 ∧ fderiv ℝ χ z u = 0 :=
      ⟨(w.outside z hz).1,by rw [(w.outside z hz).2]; rfl⟩
    have hb₁ : (∫ z, ‖⟪G (r,z),v⟫‖ ∂C.phase dx dv) ≤ B * ‖y‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hB' (norm_nonneg y))
      rw [← integral_mul_const]
      exact integral_mono hg'.norm (hiG.norm.mul_const _) fun z =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
    refine (cut_variation (w.compact.measurableSet.prod MeasurableSet.univ) hf hi'
      hw w.smooth hz w.bound (fun z => (w.derivative z u).trans
        (mul_le_mul_of_nonneg_left hu' hL))).mono ?_
    rw [mul_one,show R * ‖y‖ = k*(B*‖y‖) + k*(L*‖y‖) by unfold R; ring]
    exact add_le_add (hb'.trans (mul_le_mul_of_nonneg_left hb₁ hk))
      (mul_le_mul_of_nonneg_right hf' (by positivity))
  have h1 : ‖y.1‖ ≤ ‖y‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖y.2‖ ≤ ‖y‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hx' := hdirection h.periodicX hi.1
    ((le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)).trans hi.2.2)
    (y.1,0) y.1 (by simp [Prod.norm_def]) h1 (hx _)
  have hv' := hdirection h.periodicG hi.2.1
    ((le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)).trans hi.2.2)
    (0,y.2) y.2 (by simp [Prod.norm_def]) h2 (by
      simpa only [velocityGradient,real_inner_smul_left] using hv y.2)
  have hh := hx'.add hv'
  rw [show (y.1,(0:V)) + (0,y.2) = y by simp,← two_mul,← mul_assoc] at hh
  exact hh ψ hd hs hu

end Window

end
end JabinWang.JFA.TorusCell
