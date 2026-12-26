import JabinWang.SingularEntropySolution
import JabinWang.ExternalTests

/-!
# External drift actions on configuration tests

A smooth periodic function of a single particle is an admissible
configuration test. Its gradient vanishes in every other particle
coordinate. This isolates a single drift action while retaining the
exceptional set of times associated with the chosen test.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integrability of the external drift term in the weak equation for
each smooth periodic configuration test. -/
def FiniteExternalActions (ρ : ℝ → (Fin N → Cell d) → ℝ) (F : Cell d → E)
    (e : Fin d → E) (t : ℝ) : Prop :=
  ∀ φ, JointPeriodicTest φ → ∀ᵐ s ∂volume.restrict (Icc 0 t),
    Integrable (fun z => ∑ i, ⟪F (z.2 i), (configurationTest e φ).grad i z⟫)
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {F : Cell d → E} {e : Fin d → E} {t : ℝ}

/-- One-particle tests are smooth and periodic on the configuration space. -/
theorem PeriodicTest.configuration {φ : Cell d → ℝ} (hφ : PeriodicTest φ) (i : Fin N) :
    JointPeriodicTest (fun x : Fin N → Cell d => φ (x i)) := by
  obtain ⟨C, hC⟩ := hφ.bounded
  refine ⟨hφ.1.comp (contDiff_apply ℝ (Cell d) i),
    fun a x => hφ.2 (a i) (x i), C, fun x => ?_⟩
  exact (Real.norm_eq_abs _).symm.trans_le (hC (x i))

/-- Testing the whole configuration against a function of particle
`i` alone gives the external drift pairing for that particle. -/
theorem FiniteExternalActions.coordinate (h : FiniteExternalActions ρ F e t) (i : Fin N)
    (φ : Cell d → ℝ) (hφ : PeriodicTest φ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (fun z => ∑ j, ⟪F (z.2 i), e j⟫ * cellPartial j φ (z.2 i))
        (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) := by
  let ψ := fun x : Fin N → Cell d => φ (x i)
  filter_upwards [h ψ (hφ.configuration i)] with s hs
  refine hs.congr (ae_of_all _ fun z => ?_)
  have hd : fderiv ℝ ψ z.2 =
      (fderiv ℝ φ (z.2 i)).comp (ContinuousLinearMap.proj i) :=
    ((hφ.1.differentiable (by simp) (z.2 i)).hasFDerivAt.comp z.2
      (hasFDerivAt_apply i z.2)).fderiv
  dsimp only
  rw [Finset.sum_eq_single i]
  · simp only [configurationTest, hd, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, inner_sum, real_inner_smul_right,
      cellPartial, mul_comm]
  · intro k _ hki
    simp only [configurationTest, hd, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hki.symm, map_zero, zero_smul,
      Finset.sum_const_zero, inner_zero_right]
  · simp

/-- The regular part of the drift consists of the external field and a
bounded velocity. Removing this velocity leaves an integrable external
action on each configuration test. -/
theorem finiteExternalActions_of_regular {R : ReferenceEquation (Cell d) E}
    {V : ℝ → Cell d → E}
    (h : ∀ φ, JointPeriodicTest φ → ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (fun z => ∑ i, ⟪R.lift i z, (configurationTest e φ).grad i z⟫)
        (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hR : ∀ q x, R.drift q x = F x + V q x)
    (hm : StronglyMeasurable (Function.uncurry V))
    (hb : ∃ C, ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ x, ‖V q x‖ ≤ C)
    (hfin : ∀ s ∈ Icc 0 t, IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    FiniteExternalActions ρ F e t := by
  intro φ hφ
  obtain ⟨C, hC⟩ := hb
  have hV : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)),
      ‖V z.1 z.2‖ ≤ C :=
    (Measure.quasiMeasurePreserving_fst.ae hC).mono fun z hz => hz z.2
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
      (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae hcell
    exact hall.mono fun _ hx i _ => hx i
  filter_upwards [h φ hφ, ae_restrict_mem measurableSet_Icc] with s hi hs
  let μ := particleLaw m ρ s
  haveI : IsFiniteMeasure μ := hfin s hs
  have hpos : ∀ᵐ z ∂μ, z.2 ∈ univ.pi (fun _ => K) :=
    (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae hfull)
  have hbound := particleLaw_ae_timePosition ρ hs hV
  have hterm (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ⟪V z.1 (z.2 i), (configurationTest e φ).grad i z⟫) μ := by
    let G := fun x : Fin N → Cell d => (configurationTest e φ).grad i (0, x)
    have hc : Continuous G := by
      change Continuous (fun x => ∑ j, fderiv ℝ φ x (Pi.single i (Pi.single j 1)) • e j)
      refine continuous_finset_sum Finset.univ fun j _ => ?_
      exact ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const
    obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ : Fin N => hK).exists_bound_of_continuousOn
      hc.continuousOn
    have hπ : Measurable (timePosition (X := Cell d) i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hv : MemLp (fun z => V z.1 (z.2 i)) 2 μ :=
      MemLp.of_bound (hm.comp_measurable hπ).aestronglyMeasurable C
        (hbound.mono fun _ hz => hz i)
    have hg : MemLp ((configurationTest e φ).grad i) 2 μ :=
      MemLp.of_bound (hc.comp continuous_snd).aestronglyMeasurable B
        (hpos.mono fun _ hz => hB _ hz)
    exact integrable_score_inner hv hg
  refine (hi.sub (integrable_finset_sum Finset.univ hterm)).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply, ReferenceEquation.lift, hR, inner_add_left, Finset.sum_add_distrib,
    add_sub_cancel_right]

end JabinWang
