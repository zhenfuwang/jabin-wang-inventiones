import JabinWang.JFA.PositionPower
import JabinWang.JFA.PolynomialScore

/-!
# Grid-independent bounds for the Liouville approximation

We iterate a smooth power, then compare it with the sum of position
and velocity moments in condition (1.6).
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {p f g : Y → ℝ}
    {B A : ℝ}

theorem Moment.dominate_ae (hf : Moment m p f B) (hp : Density m p) (hg : Measurable g)
    (hn : ∀ y, 0 ≤ g y) (hA : 0 ≤ A) (h : ∀ᵐ y ∂m, g y ≤ f y * A) :
    Moment m p g (B * A) := by
  have hb : ∀ᵐ y ∂m, p y * g y ≤ p y * f y * A := by
    filter_upwards [h] with y hy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (hp.nonneg y)
  have hi := (hf.integrable.mul_const A).mono'
    (hp.measurable.mul hg).aestronglyMeasurable (hb.mono fun y hy => by
      rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg y) (hn y))]
      exact hy)
  refine ⟨hi, (integral_mono_ae hi (hf.integrable.mul_const A) hb).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hf.bound hA

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {dx dv : Measure V}
    {D : Translations dx} (P : PositionPower D) {d N : ℕ} {τ k h M T t : ℝ}
    {K : V → V → V} {q : (Fin N → Phase V) → ℝ}

namespace PositionPower

def total (k : ℝ) (y : Fin N → Phase V) := ∑ i, P.weight k (y i)

theorem total_measurable (k : ℝ) (N : ℕ) : Measurable (P.total (N := N) k) :=
  Finset.measurable_sum _ fun i _ => (P.measurable_weight k).comp (measurable_pi_apply i)

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem total_nonneg (k : ℝ) (y : Fin N → Phase V) : 0 ≤ P.total k y :=
  Finset.sum_nonneg fun i _ => (P.weight_pos k (y i)).le

theorem total_initial (hq : Density (iid (dx.prod dv) N) q)
    (hi : Moment (iid (dx.prod dv) N) q (particleMoment k) B) (hk : 0 ≤ k) :
    Moment (iid (dx.prod dv) N) q (P.total k) (B * 3^k) := by
  refine hi.dominate hq (P.total_measurable _ _) (P.total_nonneg _) (by positivity) fun y => ?_
  rw [mul_comm,particleMoment,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => P.weight_upper hk _

variable [SigmaFinite dx] [dv.IsAddHaarMeasure]

theorem total_final (hq : Density (iid (dx.prod dv) N) q)
    (hi : Moment (iid (dx.prod dv) N) q (P.total k) B) (hk : 0 ≤ k) :
    Moment (iid (dx.prod dv) N) q (particleMoment k) (B * (3 * P.factor^k)) := by
  have hP := P.positive
  refine hi.dominate_ae hq (particleMoment_measurable N hk) (particleMoment_nonneg _)
    (by positivity) ?_
  have hl (i : Fin N) := (Measure.quasiMeasurePreserving_eval
    (fun _ => dx.prod dv) i).ae (P.weight_lower dv hk)
  filter_upwards [ae_all_iff.mpr hl] with y hy
  rw [total,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hy i

theorem estimate (dv : Measure V) [dv.IsAddHaarMeasure]
    (e : OrthonormalBasis (Fin d) ℝ V) (hn : 0 < N) (hK : BoundedForce K M)
    (hτ : 0 ≤ τ) (hk : 0 ≤ k) (hh : 0 < h) (hle : h ≤ 1) :
    Lyapunov ((liouville D dv e τ hn hK).rule h) h (P.total k)
      (kickRate k M τ d) (2*k) := by
  refine ⟨P.total_measurable _ _,P.total_nonneg _,?_,?_,
    kickRate_nonneg hk hK.nonneg hτ d,by positivity⟩
  · intro p hp y
    simp only [total,Finset.expect_sum_comm,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    let b := particleDrift Prod.fst K N 0 y
    exact kicked_power e hk hτ hh hle (P.proj (y i).1,(y i).2) (b := b) i
      (hK.particleDrift_le Prod.fst hn _ y i)
  · intro y
    rw [total,total,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => P.stream_bound hk hh hle (y i).1 (y i).2

theorem uniform (e : OrthonormalBasis (Fin d) ℝ V) (hn : 0 < N) (hK : BoundedForce K M)
    (hτ : 0 ≤ τ) (hk : 0 ≤ k) (hq : Density (iid (dx.prod dv) N) q)
    (hi : Integrable (particleMoment k) (lawOfDensity (iid (dx.prod dv) N) q)) (T : ℝ)
    (P : PositionPower D) :
    ∃ B : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ t ∈ Icc 0 T,
      Moment (iid (dx.prod dv) N) (((liouville D dv e τ hn hK).rule h).before hq h t)
        (particleMoment k) B ∧
      Moment (iid (dx.prod dv) N) (((liouville D dv e τ hn hK).rule h).after hq h t)
        (particleMoment k) B := by
  have hf := P.total_initial hq ⟨(hq.weighted _).mp hi,le_rfl⟩ hk
  let C := kickRate k M τ d
  refine ⟨(∫ y, q y * particleMoment k y ∂iid (dx.prod dv) N) * 3^k *
    Real.exp ((C+2*k)*T+C) * (3 * P.factor^k),fun h hh hle t ht => ?_⟩
  let R := (liouville D dv e τ hn hK).rule h
  obtain ⟨h1,h2⟩ := (P.estimate dv e hn hK hτ hk hh hle).uniform hq hf hh hle ht
  exact ⟨P.total_final (R.before_density hq h t) h1 hk,
    P.total_final (R.after_density hq h t) h2 hk⟩

end PositionPower

end
end JabinWang.JFA.Split
