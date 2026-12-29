import JabinWang.JFA.RelativeLimit

/-!
# Comparison of the polynomial gradient envelopes on a cell
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}

variable {C : ℝ} {D : Translations dx}

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem RelativeBound.to_weight [SigmaFinite dv] (P : PositionPower D)
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hp : Density (dx.prod dv) p)
    (h : RelativeBound (dx.prod dv) p (phaseMoment k) C) :
    RelativeBound (dx.prod dv) p (P.weight k) (C * (3 * P.factor^k)) := by
  filter_upwards [h,P.weight_lower dv hk] with z hz hw
  refine hz.trans (mul_le_mul_of_nonneg_left ?_ (hp.nonneg _))
  exact (mul_le_mul_of_nonneg_left hw hC).trans_eq (by ring)

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem RelativeBound.of_weight (P : PositionPower D)
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hp : Density μ p)
    (h : RelativeBound μ p (P.weight k) C) :
    RelativeBound μ p (phaseMoment k) (C * (3:ℝ)^k) := by
  filter_upwards [h] with z hz
  refine hz.trans (mul_le_mul_of_nonneg_left ?_ (hp.nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.weight_upper hk z) hC

theorem envelope_growth {a b T : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ T) :
    a * Real.exp (b*T) ≤ max a b * Real.exp (max a b * T) :=
  mul_le_mul (le_max_left _ _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))
    (Real.exp_pos _).le (ha.trans (le_max_left _ _))

variable [SigmaFinite dx] [dv.IsAddHaarMeasure] {dx₀ : Measure V} [dx₀.IsAddHaarMeasure]
    {l : V → V} {B : ℝ} {O : Set (Phase V)} [IsLocallyFiniteMeasure dx]

theorem Window.polynomial (u : Window M δ θ B T)
    (ho : dx.prod dv = (dx₀.prod dv).restrict O) (hm : MeasurableSet O)
    (hK : BoundedForce (convolutionForce l) M) (hl : CompatibleKernel D l)
    (hp : Profile D dv L A p) (he : EnergyBound (dx.prod dv) p δ θ)
    (P : PositionPower D)
    (hq : StrongPath (dx.prod dv) (vlasov D dv e 0 hK).rule hp.toDensity D.reducePhase
        (L * (2 * Real.exp B)) A q T)
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hr : RelativeBound (dx.prod dv) p (phaseMoment k) C) :
    ∃ F ≥ 0, ∀ t ∈ Icc 0 T,
      RelativeBound (dx.prod dv) (q t) (phaseMoment k) (F * Real.exp (F*T)) := by
  have ha : dx.prod dv ≪ dx₀.prod dv := by
    rw [ho]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  let H := C * (3 * P.factor^k)
  let R := powerRate k M B d
  let F := max (H * (3:ℝ)^k) R
  have hh : 0 ≤ H := by have := P.positive; unfold H; positivity
  have hg : 0 ≤ H * (3:ℝ)^k := by positivity
  refine ⟨F,hg.trans (le_max_left _ _),fun t ht => ?_⟩
  have hv (n) := (u.grid ha hK hl hp he e 0 n ht).1.toRegular
  have hw := (hq.localLimit _ ht).local_weak hv (hq.regular t) ho hm
  have hi n : RelativeBound (dx.prod dv)
      (incoming (vlasov D dv e 0 hK).rule hp.toDensity n t)
      (phaseMoment k) (H * Real.exp (R*T) * (3:ℝ)^k) :=
    (u.incoming_relative ha hK hl hp he P e hk hh
      (hr.to_weight P hk hC hp.toDensity) n ht).of_weight P hk (by positivity) (hv n).toDensity
  refine (hw.relative_limit hv (hq.regular t) hi (phaseMoment_continuous hk)).mono
    (hq.regular t).toDensity (fun z => (phaseMoment_pos _ _).le) ?_
  rw [mul_right_comm H]
  exact envelope_growth hg u.time.le


end
end JabinWang.JFA.Split
