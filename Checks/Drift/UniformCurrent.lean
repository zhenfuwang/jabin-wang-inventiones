import JabinWang.RegularCurrent

/-!
# The current of a spatial drift under a uniform particle law

For a uniform density, an integrable spatial field gives a finite
current against every smooth periodic configuration test. On a time
interval of length one, square integrability of a single lifted drift
would imply square integrability of the original spatial field.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {R : ReferenceEquation (Cell d) E} {F : Cell d → E}

/-- Every finite number of uniform particles admits a tested current
for an integrable spatial drift, on an arbitrary time interval. -/
theorem uniform_testedCurrent (e : Fin d → E) (t : ℝ)
    (hR : ∀ q x, R.drift q x = F x) (hm : StronglyMeasurable F)
    (hi : Integrable (fun x => ‖F x‖) (torusVolume d)) :
    TestedCurrent (N := N) (fun _ _ => 1) R e t := by
  intro φ hφ η hη _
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
  let G := fun (i : Fin N) (x : Fin N → Cell d) => (configurationTest e φ).grad i (0, x)
  have hterm (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (fun x => ⟪F (x i), G i x⟫) m := by
    have hc : Continuous (G i) := by
      change Continuous (fun x => ∑ j, fderiv ℝ φ x (Pi.single i (Pi.single j 1)) • e j)
      refine continuous_finset_sum Finset.univ fun j _ => ?_
      exact ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const
    obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ : Fin N => hK).exists_bound_of_continuousOn
      hc.continuousOn
    have hv : Integrable (fun x => ‖F (x i)‖) m :=
      (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).integrable_comp_of_integrable hi
    refine (hv.mul_const B).mono' ((hm.comp_measurable (measurable_pi_apply i)).inner
      hc.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards [hfull] with x hx
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _))
  have ht : Integrable η (volume.restrict (Ioc 0 t)) := hη.continuous.integrableOn_Ioc
  refine (ht.mul_prod (integrable_finset_sum Finset.univ hterm)).congr (ae_of_all _ fun z => ?_)
  simp only [one_mul, ReferenceEquation.lift, hR, G, configurationTest, mul_comm]

omit [InnerProductSpace ℝ E] in
/-- The position of each particle under the uniform space-time law on
the unit interval has exactly the normalized cell measure. -/
theorem memLp_of_uniform_lift (i : Fin N) (hR : ∀ q x, R.drift q x = F x)
    (hm : StronglyMeasurable F)
    (h : MemLp (R.lift i) 2
      (particleLaw (Measure.pi fun _ => torusVolume d) (fun _ _ => 1) 1)) :
    MemLp F 2 (torusVolume d) := by
  let m := (volume : Measure ℝ).restrict (Ioc 0 1)
  let ν := Measure.pi (fun _ : Fin N => torusVolume d)
  haveI : IsProbabilityMeasure m := ⟨by simp [m]⟩
  have hπ : MeasurePreserving (fun z => z.2 i) (m.prod ν) (torusVolume d) :=
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).comp measurePreserving_snd
  rw [← hπ.map_eq, memLp_map_measure_iff hm.aestronglyMeasurable hπ.aemeasurable]
  unfold ReferenceEquation.lift at h
  simpa only [particleLaw, ENNReal.ofReal_one, withDensity_const, one_smul,
    hR, Function.comp_def] using h

end JabinWang
