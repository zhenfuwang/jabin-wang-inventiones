import JabinWang.RowLimit

/-!
# Shifting spatial derivatives in particle tests

The continuous representative and its bounded gradient agree with the
input fields at almost every translated particle position. Consequently
the same smooth approximations work with the original measurable data.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {N d : ℕ} {E : Type*} {r v : ℝ → Cell d → ℝ}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {t c s M : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

theorem particleLaw_ae_first (ρ : ℝ → (Fin N → Cell d) → ℝ) (hs : s ∈ Icc 0 t)
    {p : ℝ → Prop} (hp : ∀ᵐ q ∂volume.restrict (Icc 0 t), p q) :
    ∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s, p z.1 := by
  have hsub : Ioc 0 s ⊆ Icc 0 t := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae_restrict_of_subset hsub hp))

private theorem translated_ae [SFinite μ] {a b : ℝ → Cell d → ℝ}
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (he : ∀ᵐ z ∂μ, a z.1 =ᵐ[volume] b z.1) (i : Fin N) :
    ∀ᵐ z ∂μ.prod (torusVolume d), a z.1.1 (z.1.2 i - z.2) = b z.1.1 (z.1.2 i - z.2) := by
  have hm : Measurable (fun z : (ℝ × (Fin N → Cell d)) × Cell d =>
      (z.1.1, z.1.2 i - z.2)) := by fun_prop
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (ha.comp hm) (hb.comp hm))).mpr ?_
  filter_upwards [he] with z hz
  exact ae_restrict_of_ae ((Measure.measurePreserving_sub_left volume
    (z.2 i)).quasiMeasurePreserving.ae hz)

theorem RowApproximation.congr [SFinite μ] (h : RowApproximation μ v Q)
    (hv : Measurable (Function.uncurry v)) (hr : Measurable (Function.uncurry r))
    (hq : ∀ j, Measurable (fun z : ℝ × Cell d => (Q z.1).grad j z.2))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (he : ∀ᵐ z ∂μ, v z.1 =ᵐ[volume] r z.1)
    (hd : ∀ᵐ z ∂μ, ∀ j, (Q z.1).grad j =ᵐ[volume] (P z.1).grad j) :
    RowApproximation μ r P := by
  intro j i
  obtain ⟨φ, hφ, hp, hb, hl⟩ := h j i
  have he' := translated_ae (μ := μ) (a := fun q => (Q q).grad j) (b := fun q => (P q).grad j)
    (hq j) (hg j) (hd.mono fun _ hq' => hq' j) i
  refine ⟨φ, hφ, hp, hb, ?_⟩
  filter_upwards [hl, translated_ae hv hr he i, he'] with z hz heq heq'
  exact ⟨heq ▸ hz.1, heq' ▸ hz.2⟩

theorem SobolevReference.rowApproximation
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]
    (h : SobolevReference r v P Q R t c M)
    (ht : 0 < t) (hs : s ∈ Icc 0 t) (hr : Measurable (Function.uncurry r))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hi : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume)) :
    RowApproximation (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) r P := by
  have hq : RowApproximation (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) v Q := by
    intro j i
    exact h.slab.shiftedApproximation (ρ := ρ) (G := sobolevGradientBound d M) (M := M) ht
      (fun q _ => h.fields.gradient_bound q) (ae_of_all _ h.fields.hessian_bound)
      hi h.equation hs j i
  apply RowApproximation.congr hq h.slab.measurable hr h.fields.grad hg
  · exact particleLaw_ae_first (p := fun q => v q =ᵐ[volume] r q) ρ hs h.agree
  · exact particleLaw_ae_first (p := fun q => ∀ j, (Q q).grad j =ᵐ[volume] (P q).grad j)
      ρ hs h.fields.grad_eq

end JabinWang
