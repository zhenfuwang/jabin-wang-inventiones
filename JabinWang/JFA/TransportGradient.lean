import JabinWang.JFA.InverseLift

/-!
# Stability of the full score under a random transport step

All branches have the same distortion bound. The exponential cost
uses a correspondingly smaller exponent. A separate estimate tracks
a polynomial envelope in the deterministic case.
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

def RelativeBound (μ : Measure (Phase V)) (p w : Phase V → ℝ) (B : ℝ) :=
  ∀ᵐ z ∂μ, ‖fderiv ℝ p z‖ ≤ p z * (B * w z)

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem RelativeBound.mono {w : Phase V → ℝ} {B B' : ℝ} (h : RelativeBound μ p w B)
    (hp : Density μ p) (hw : ∀ z, 0 ≤ w z) (hb : B ≤ B') : RelativeBound μ p w B' := by
  filter_upwards [h] with z hz
  exact hz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (hw z)) (hp.nonneg z))

variable {D : Translations dx} {J : Type*} [Fintype J] [DecidableEq J] {C B δ' H : ℝ}
    {S : (J → Bool) → Shuffle (dx.prod dv)} {w : Phase V → ℝ}
    (R : ∀ i, InverseLift D μ (S i) C) (hp : Profile D dv L A p)
include R hp

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem advance_profile : Profile D dv (L*C) A (advance S p) := by
  have hs : Stable D (advance S p) := fun x z =>
    Finset.expect_congr rfl fun i _ => (R i).stable hp.stable x z
  refine ⟨⟨density S hp.toDensity,((R (fun _ => false)).profile hp).positive,
    average_lip (p := fun i => (S i).push p) (fun i => ((R i).profile hp).lip),?_,hs.reduce⟩,hs⟩
  exact fun z => (Finset.expect_le_expect (g := fun _ => A)
    fun i _ => hp.bounded ((S i).back z)).trans (Fintype.expect_const _).le

variable [μ.IsAddHaarMeasure] (hm : dx.prod dv ≪ μ)
include hm

theorem advance_gradient : ∀ᵐ z ∂dx.prod dv,
    ‖fderiv ℝ (advance S p) z‖ ≤ advance S (fun y => ‖fderiv ℝ p y‖) z * C := by
  filter_upwards [ae_all_iff.mpr fun i => (R i).gradient hm hp] with z hz
  refine (average_gradient (p := fun i => (S i).push p) (fun i => (hz i).1)).trans ?_
  rw [advance,Finset.expect_mul]
  exact Finset.expect_le_expect fun i _ => (hz i).2

theorem advance_energy (he : EnergyBound (dx.prod dv) p δ θ) (hd : 0 < δ') (hb : δ' * C ≤ δ) :
    EnergyBound (dx.prod dv) (advance S p) δ' θ := by
  have hq := advance_profile R hp
  have hu : ∀ᵐ z ∂dx.prod dv, energy δ' (advance S p) z ≤ advance S (energy δ p) z := by
    filter_upwards [advance_gradient R hp hm] with z hz
    exact average_energy (p := fun i => (S i).push p)
      (r := fun i => ‖fderiv ℝ p ((S i).back z)‖)
      (fun _ => hp.nonneg _) (fun _ hi =>
        (congrArg norm (zero_derivative hp.nonneg hi)).trans norm_zero)
      (fun i => norm_nonneg (fderiv ℝ p ((S i).back z))) hq.nonneg rfl hd hb hz
  have hi (i) : Integrable (fun z => energy δ p ((S i).back z)) (dx.prod dv) :=
    (S i).inverse.integrable_comp_of_integrable he.integrable
  have hj : Integrable (energy δ' (advance S p)) (dx.prod dv) := by
    refine (integrable_avg hi).mono' (energy_measurable δ' hq.continuous).aestronglyMeasurable ?_
    filter_upwards [hu] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ energy δ' (advance S p) z from
      expCost_nonneg (hq.nonneg z) _)]
    exact hz
  refine ⟨hd,hj,(integral_mono_ae hj (integrable_avg hi) hu).trans ?_⟩
  rw [integral_avg hi]
  simp only [fun i => (S i).pull (energy_measurable δ hp.continuous),Fintype.expect_const]
  exact he.bound

theorem advance_relative (hr : RelativeBound (dx.prod dv) p w B) (hb : 0 ≤ B)
    (hw : ∀ i z, w ((S i).back z) ≤ w z * H) :
    RelativeBound (dx.prod dv) (advance S p) w (B * H * C) := by
  have hc := (R (fun _ => false)).positive
  filter_upwards [advance_gradient R hp hm,ae_all_iff.mpr fun i =>
    (S i).inverse.quasiMeasurePreserving.ae hr] with z hz hy
  refine hz.trans ?_
  rw [advance,advance,Finset.expect_mul,Finset.expect_mul]
  refine Finset.expect_le_expect fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right ((hy i).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hw i z) hb) (hp.nonneg _))) hc).trans_eq (by ring)


end
end JabinWang.JFA.Split
