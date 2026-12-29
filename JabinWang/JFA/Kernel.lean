import JabinWang.JFA.WeakScore
import JabinWang.EmpiricalDiagonal

/-!
# Essentially bounded convolution kernels

A null set can be removed from the force without changing any off-diagonal
term under an absolutely continuous law. Self-interaction requires the
separate convention K(0) = 0 used after (1.14).
-/

namespace JabinWang.JFA

open MeasureTheory Filter
open scoped ENNReal

variable {X V : Type*} [MeasurableSpace X] [AddCommGroup X] [MeasurableSub₂ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {dx : Measure X} {k l : X → V}

omit [InnerProductSpace ℝ V] in
/-- Fix a measurable version without increasing the essential bound. -/
theorem bounded_version [MeasurableSingletonClass X] [NoAtoms dx] (hk : MemLp k ∞ dx) :
    ∃ l : X → V, l =ᵐ[dx] k ∧ l 0 = 0 ∧
      BoundedForce (fun x y => l (x-y)) (eLpNorm k ∞ dx).toReal := by
  classical
  let u := hk.1.mk k
  let M := (eLpNorm k ∞ dx).toReal
  have hm : Measurable u := hk.1.stronglyMeasurable_mk.measurable
  let l (x : X) : V := if x ≠ 0 ∧ ‖u x‖ ≤ M then u x else 0
  have hl : Measurable l := Measurable.ite
    ((measurableSet_singleton 0).compl.inter (measurableSet_le hm.norm measurable_const))
    hm measurable_const
  refine ⟨l, ?_, by simp [l], hl.comp (measurable_fst.sub measurable_snd),
    ENNReal.toReal_nonneg, ?_⟩
  · have hb : ∀ᵐ x ∂dx, ‖k x‖ₑ ≤ eLpNorm k ∞ dx := by
      rw [eLpNorm_exponent_top]
      exact ae_le_eLpNormEssSup
    have hz : ∀ᵐ x ∂dx, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hz,hb,hk.1.ae_eq_mk] with x hx h h'
    have hmk : u x = k x := h'.symm
    have he : ‖k x‖ ≤ M := by simpa only [toReal_enorm'] using ENNReal.toReal_mono hk.2.ne h
    simp [l,hmk,hx,he]
  · intro x y
    unfold l
    split
    · exact ‹_ ∧ _›.2
    · rw [norm_zero]; exact ENNReal.toReal_nonneg

variable [MeasurableAdd X] [MeasurableNeg X] [dx.IsAddLeftInvariant] [dx.IsNegInvariant]
  {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {π : Z → X}
  (hπ : Measure.QuasiMeasurePreserving π μ dx) (he : k =ᵐ[dx] l)

include hπ he

omit [MeasurableSub₂ X] [MeasurableSpace V] [BorelSpace V] in
/-- Equality of fields is pointwise in the observing position. -/
theorem field_congr (x : X) :
    field μ π (fun a b => k (a-b)) x = field μ π (fun a b => l (a-b)) x :=
  integral_congr_ae (hπ.ae ((dx.measurePreserving_sub_left x).quasiMeasurePreserving.ae he))

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem pair_congr [SFinite μ] :
    ∀ᵐ z ∂μ.prod μ, k (π z.1 - π z.2) = l (π z.1 - π z.2) := by
  obtain ⟨s,hs,hms,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have hgood : ∀ᵐ x ∂dx, x ∉ s := by simpa [ae_iff] using hz
  have hpair : ∀ᵐ z ∂μ.prod μ, π z.1 - π z.2 ∉ s := by
    apply (Measure.ae_prod_iff_ae_ae (hms.compl.preimage
      ((hπ.measurable.comp measurable_fst).sub (hπ.measurable.comp measurable_snd)))).mpr
    exact ae_of_all μ fun z =>
      hπ.ae ((dx.measurePreserving_sub_left (π z)).quasiMeasurePreserving.ae hgood)
  exact hpair.mono fun _ hx => by_contra fun h => hx (hs h)

omit [MeasurableSpace V] [BorelSpace V] in
theorem remainder_congr [IsProbabilityMeasure μ] {N : ℕ} (hn : 0 < N)
    (h0 : k 0 = l 0) (S : Z → V) :
    remainder μ π (fun a b => k (a-b)) S =ᵐ[iid μ N]
      remainder μ π (fun a b => l (a-b)) S := by
  let F := fluctuation μ π (fun a b => k (a-b)) S
  let G := fluctuation μ π (fun a b => l (a-b)) S
  have h : Function.uncurry F =ᵐ[μ.prod μ] Function.uncurry G := by
    filter_upwards [pair_congr hπ he] with z hz
    simp only [F,G,Function.uncurry,fluctuation,field_congr hπ he,hz]
  have hdiag : ∀ᵐ z ∂μ, F z z = G z z + 0 :=
    ae_of_all μ fun z => by simp only [F,G,fluctuation,field_congr hπ he,sub_self,h0,add_zero]
  exact (meanInteraction_diagonal_shift hn h hdiag).mono fun _ hx => hx.trans (add_zero _)

omit he in
/-- Theorem 3 under the essential, rather than pointwise, force bound. -/
theorem theorem3_ae [IsProbabilityMeasure μ] [MeasurableSingletonClass X] [NoAtoms dx]
    [SecondCountableTopology V] [CompleteSpace V] {N : ℕ} (hn : 0 < N)
    {S : Z → V} (hs : VelocityScore μ π S)
    (hk : MemLp k ∞ dx) (h0 : k 0 = 0)
    (hfin : lpRate μ (fun z => ‖S z‖) < ⊤)
    (hsmall : (eLpNorm k ∞ dx).toReal * (lpRate μ (fun z => ‖S z‖)).toReal <
      1 / (8 * Real.exp 1 ^ 2)) :
    let r := ratio (eLpNorm k ∞ dx).toReal (lpRate μ (fun z => ‖S z‖)).toReal
    let W := fun z : Fin N → Z => Real.exp |remainder μ π (fun a b => k (a-b)) S z|
    Integrable W (iid μ N) ∧ (∫ z, W z ∂iid μ N) ≤ 5 + 6 * (r / (1 - r ^ 2)) ^ 2 := by
  obtain ⟨k',he',hz,hk'⟩ := bounded_version hk
  have hagree := (remainder_congr hπ he' hn (hz.trans h0.symm) S).fun_comp
    (fun x => Real.exp |x|)
  obtain ⟨hi,hb⟩ := theorem3 hk' hs hn hfin hsmall
  exact ⟨hi.congr hagree, (integral_congr_ae hagree.symm).trans_le hb⟩

end JabinWang.JFA
