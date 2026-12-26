import JabinWang.EssentialTrace

/-!
# The Liouville equation on joint periodic tests

Equation (6) is tested against a smooth time factor and a smooth periodic
function of the whole configuration. The drift acts distributionally on
the spatial gradient. The diffusion acts on the classical Laplacian of the
test, so it needs no spatial derivatives of the particle density.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {N d : ℕ}

/-- Sum of the spatial Laplacians over all particles. -/
noncomputable def jointLaplacian (φ : (Fin N → Cell d) → ℝ) (x : Fin N → Cell d) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin d, fderiv ℝ
    (fun y => fderiv ℝ φ y (Pi.single i (Pi.single j 1))) x (Pi.single i (Pi.single j 1))

theorem continuous_jointLaplacian {φ : (Fin N → Cell d) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (jointLaplacian φ) := by
  have hdir (v : Fin N → Cell d) : ContDiff ℝ ∞ (fun y => fderiv ℝ φ y v) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  unfold jointLaplacian
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact ((hdir (Pi.single i (Pi.single j 1))).continuous_fderiv (by simp)).clm_apply
    continuous_const

/-- The weak time derivative includes the initial pairing. The drift
argument is the signed action of the transport field on the test gradient,
including the external field and the possibly singular interaction. -/
def JointLiouvilleEquation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (drift : ((Fin N → Cell d) → ℝ) → ℝ → ℝ) (σN t : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  ∀ φ, JointPeriodicTest φ → IntervalIntegrable (drift φ) volume 0 t ∧
    ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η t = 0 →
      (∫ s in (0 : ℝ)..t, ((∫ x, ρ s x * φ x ∂m) - (∫ x, ρ 0 x * φ x ∂m)) * deriv η s) =
        -(∫ s in (0 : ℝ)..t,
          (drift φ s + σN * (∫ x, ρ s x * jointLaplacian φ x ∂m)) * η s)

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {t σN : ℝ}
  {drift : ((Fin N → Cell d) → ℝ) → ℝ → ℝ}

/-- Continuity on the cover is enough for the time pairing. The closed
unit cells form a compact set of full product measure. -/
theorem intervalIntegrable_joint_pairing (ht : 0 < t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    {φ : (Fin N → Cell d) → ℝ} (hφ : Continuous φ) :
    IntervalIntegrable (fun s => ∫ x, ρ s x * φ x ∂Measure.pi (fun _ => torusVolume d))
      volume 0 t := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let K := univ.pi (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcell : ∀ᵐ x ∂torusVolume d, x ∈ K := by
    unfold torusVolume
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      with x hx
    exact fun j hj => Ico_subset_Icc_self (hx j hj)
  have hfull : ∀ᵐ x ∂m, x ∈ univ.pi (fun _ => K) := by
    have hall : ∀ᵐ x ∂m, ∀ i, x i ∈ K := ae_all_iff.mpr fun i =>
      let hev := measurePreserving_eval (fun _ : Fin N => torusVolume d) i
      hev.quasiMeasurePreserving.tendsto_ae.eventually hcell
    exact hall.mono fun _ hx i _ => hx i
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin N => hK).exists_bound_of_continuousOn
    hφ.continuousOn
  have hmeas : StronglyMeasurable (fun s => ∫ x, ρ s x * φ x ∂m) :=
    (hm.mul (hφ.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hi := integrable_of_integral_eq_one (hmass s hs)
  refine (norm_integral_le_of_norm_le (hi.mul_const C) ?_).trans_eq ?_
  · filter_upwards [hfull] with x hx
    rw [norm_mul, Real.norm_of_nonneg (hp s x)]
    exact mul_le_mul_of_nonneg_left (hC x hx) (hp s x)
  · rw [integral_mul_const, hmass s hs, one_mul]

/-- The drift and diffusion give an integrable source for the scalar
distributional balance of every joint test. -/
theorem JointLiouvilleEquation.balance (h : JointLiouvilleEquation ρ drift σN t) (ht : 0 < t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi (fun _ => torusVolume d)) = 1) :
    JointWeakBalance ρ t := by
  intro φ hφ
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let w := fun s => drift φ s + σN * (∫ x, ρ s x * jointLaplacian φ x ∂m)
  have hdiff := intervalIntegrable_joint_pairing ht hm hp hmass (continuous_jointLaplacian hφ.1)
  obtain ⟨hd, heq⟩ := h φ hφ
  exact ⟨fun s => ∫ u in (0 : ℝ)..s, w u,
    intervalIntegrable_joint_pairing ht hm hp hmass hφ.1.continuous,
    w, hd.add (hdiff.const_mul σN), ae_of_all _ fun _ => rfl, heq⟩

/-- A change of representatives preserves the weak equation, provided
the initial law and the space-time law agree. The drift is already a
distributional action. -/
theorem JointLiouvilleEquation.congr {q : ℝ → (Fin N → Cell d) → ℝ}
    (h : JointLiouvilleEquation ρ drift σN t) (ht : 0 ≤ t)
    (h₀ : q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0)
    (hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) :
    JointLiouvilleEquation q drift σN t := by
  intro φ hφ
  obtain ⟨hi, hw⟩ := h φ hφ
  refine ⟨hi, fun η hη hend => ?_⟩
  have hs : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s := by
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    exact hae
  have hpair (s : ℝ) (heq : q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s)
      (ψ : (Fin N → Cell d) → ℝ) :
      (∫ x, q s x * ψ x ∂Measure.pi (fun _ => torusVolume d)) =
        ∫ x, ρ s x * ψ x ∂Measure.pi (fun _ => torusVolume d) :=
    integral_congr_ae (heq.mono fun x hx => congrArg (· * ψ x) hx)
  refine Eq.trans ?_ ((hw η hη hend).trans ?_)
  · refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [hs] with s heq
    rw [hpair s heq φ, hpair 0 h₀ φ]
  · apply congrArg Neg.neg
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [hs] with s heq
    rw [hpair s heq (jointLaplacian φ)]

end JabinWang
