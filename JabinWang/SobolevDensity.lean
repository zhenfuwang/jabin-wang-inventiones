import JabinWang.SobolevTime

/-!
# Continuous probability densities on the torus

Periodicity, the lower bound and unit mass are initially required only at
almost every time. Continuity transfers these properties to every time,
including the initial and terminal traces.
-/

namespace JabinWang.SpatialTestBalance
open MeasureTheory Set Filter

variable {d : ℕ} {f g r : ℝ → Cell d → ℝ} {T L c : ℝ}

private theorem continuous_slice (hr : Continuous (Function.uncurry r)) (s : ℝ) :
    Continuous (r s) :=
  hr.comp (continuous_const.prodMk continuous_id)

private theorem continuous_path (hr : Continuous (Function.uncurry r)) (x : Cell d) :
    Continuous (fun s => r s x) :=
  hr.comp (continuous_id.prodMk continuous_const)

private theorem periodic_of_ae (ht : 0 < T) (hr : Continuous (Function.uncurry r))
    (he : ∀ᵐ s ∂volume.restrict (Icc 0 T), r s =ᵐ[volume] f s)
    (hp : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ∀ b : Fin d → ℤ, Function.Periodic (f s) (fun j => (b j : ℝ))) :
    ∀ s ∈ Icc 0 T, ∀ b : Fin d → ℤ, Function.Periodic (r s) (fun j => (b j : ℝ)) := by
  intro s hs b x
  let v : Cell d := fun j => (b j : ℝ)
  refine Measure.eqOn_Icc_of_ae_eq volume ht.ne ?_
    (continuous_path hr (x + v)).continuousOn (continuous_path hr x).continuousOn hs
  filter_upwards [he, hp] with t het hpt
  have heq : (fun y => r t (y + v)) = r t := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_
      ((continuous_slice hr t).comp (continuous_id.add continuous_const)) (continuous_slice hr t)
    filter_upwards [(measurePreserving_add_right volume v).quasiMeasurePreserving.ae het, het]
      with y hyv hy
    exact hyv.trans ((hpt b y).trans hy.symm)
  exact congrFun heq x

private theorem lower_of_ae (ht : 0 < T) (hr : Continuous (Function.uncurry r))
    (he : ∀ᵐ s ∂volume.restrict (Icc 0 T), r s =ᵐ[volume] f s)
    (hl : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume, c ≤ f s x) :
    ∀ s ∈ Icc 0 T, ∀ x, c ≤ r s x := by
  intro s hs x
  refine le_of_ae_le_Icc ht continuousOn_const.lowerSemicontinuousOn
    (continuous_path hr x).continuousOn ?_ s hs
  filter_upwards [he, hl] with t het hlt
  have heq : (fun y => max c (r t y)) = r t := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_
      (continuous_const.max (continuous_slice hr t)) (continuous_slice hr t)
    filter_upwards [het, hlt] with y hy hly
    exact max_eq_right (hy.symm ▸ hly)
  exact max_eq_right_iff.mp (congrFun heq x)

/-- The closed unit cell gives a common compact support for the restricted
measure. No pointwise upper bound on the input density is needed. -/
private theorem mass_of_ae (ht : 0 < T) (hr : Continuous (Function.uncurry r))
    (he : ∀ᵐ s ∂volume.restrict (Icc 0 T), r s =ᵐ[volume] f s)
    (hmass : ∀ᵐ s ∂volume.restrict (Icc 0 T), (∫ x, f s x ∂torusVolume d) = 1) :
    ∀ s ∈ Icc 0 T, (∫ x, r s x ∂torusVolume d) = 1 := by
  let K := univ.pi fun _ : Fin d => Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcell : ∀ᵐ x ∂torusVolume d, x ∈ K := by
    unfold torusVolume
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      with x hx
    exact fun j hj => Ico_subset_Icc_self (hx j hj)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hK).exists_bound_of_continuousOn
    hr.continuousOn
  have hcont : ContinuousOn (fun s => ∫ x, r s x ∂torusVolume d) (Icc 0 T) :=
    continuousOn_of_dominated (bound := fun _ => C)
      (fun s _ => (continuous_slice hr s).aestronglyMeasurable)
      (fun s hs => hcell.mono fun x hx => hC (s, x) ⟨hs, hx⟩)
      (integrable_const C) (ae_of_all _ fun x => (continuous_path hr x).continuousOn)
  intro s hs
  refine Measure.eqOn_Icc_of_ae_eq volume ht.ne ?_ hcont continuousOn_const hs
  filter_upwards [he, hmass] with t het hmt
  exact (integral_congr_ae (ae_restrict_of_ae het)).trans hmt

/-- Construction of a continuous periodic representative, preserving the
initial density and all probability constraints. Clamping the time coordinate
outside the interval makes the chosen extension globally measurable. -/
theorem continuousDensity (h : SpatialTestBalance f T) (ht : 0 < T)
    (h₀ : LocallyIntegrable (f 0) volume) (hL : 0 ≤ L)
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ∃ u : Cell d → ℝ, u =ᵐ[volume] f s ∧ ∀ x y, dist (u x) (u y) ≤ L * dist x y)
    (hp : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ∀ b : Fin d → ℤ, Function.Periodic (f s) (fun j => (b j : ℝ)))
    (hl : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume, c ≤ f s x)
    (hmass : ∀ᵐ s ∂volume.restrict (Icc 0 T), (∫ x, f s x ∂torusVolume d) = 1) :
    ∃ r : ℝ → Cell d → ℝ, ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) ∧
      Measurable (Function.uncurry r) ∧ r 0 =ᵐ[volume] f 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T), r s =ᵐ[volume] f s) ∧
      (∀ s ∈ Icc 0 T, ∀ x y, dist (r s x) (r s y) ≤ L * dist x y) ∧
      (∀ s ∈ Icc 0 T, ∀ b : Fin d → ℤ, Function.Periodic (r s) (fun j => (b j : ℝ))) ∧
      ∀ s ∈ Icc 0 T, (∀ x, c ≤ r s x) ∧ (∫ x, r s x ∂torusVolume d) = 1 := by
  obtain ⟨u, hu, hu₀, hue, hul⟩ := h.continuousRepresentative ht h₀ hL hs
  let τ := fun s : ℝ => max 0 (min s T)
  have hτ : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  have hmem (s) : τ s ∈ Icc 0 T := ⟨le_max_left _ _, max_le ht.le (min_le_right _ _)⟩
  have heq {s} (hs : s ∈ Icc 0 T) : τ s = s := by
    simp only [τ, min_eq_left hs.2, max_eq_right hs.1]
  let r := u ∘ τ
  have hr : Continuous (Function.uncurry r) :=
    hu.comp_continuous ((hτ.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨hmem z.1, mem_univ _⟩)
  have he : ∀ᵐ s ∂volume.restrict (Icc 0 T), r s =ᵐ[volume] f s := by
    filter_upwards [hue, ae_restrict_mem measurableSet_Icc] with s hse hst
    simpa only [r, Function.comp_apply, heq hst] using hse
  refine ⟨r, hr.continuousOn, hr.measurable, ?_, he, fun s _ => hul _ (hmem s),
    periodic_of_ae ht hr he hp, fun s hst =>
      ⟨lower_of_ae ht hr he hl s hst, mass_of_ae ht hr he hmass s hst⟩⟩
  simpa only [r, Function.comp_apply, heq (left_mem_Icc.mpr ht.le)] using hu₀

end JabinWang.SpatialTestBalance

namespace JabinWang.ReferenceTimeEquation
open MeasureTheory Set

variable {d : ℕ} {f g r : ℝ → Cell d → ℝ} {T : ℝ}

/-- The initial trace and the equivalence class on the open time slab
determine the distributional time equation. -/
theorem congr (h : ReferenceTimeEquation f g T) (ht : 0 ≤ T)
    (hinit : r 0 =ᵐ[volume] f 0)
    (he : ∀ᵐ s ∂volume.restrict (Icc 0 T), r s =ᵐ[volume] f s) :
    ReferenceTimeEquation r g T := by
  intro ψ hψ hc η hη hend
  have hpair (s : ℝ) (hs : r s =ᵐ[volume] f s) :
      (∫ x, r s x * ψ x) = ∫ x, f s x * ψ x :=
    integral_congr_ae (hs.mul (ae_eq_refl ψ))
  refine Eq.trans ?_ (h ψ hψ hc η hη hend)
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
  filter_upwards [he] with s hs
  rw [hpair s hs, hpair 0 hinit]

end JabinWang.ReferenceTimeEquation
