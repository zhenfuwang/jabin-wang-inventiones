import JabinWang.TorusTests

/-!
# From weak derivatives on slices to space-time derivatives

Compact support of a space-time test bounds the support of every slice
by the corresponding projection. Fubini then integrates the weak identity
on almost every slice, with the same coordinate direction on the cover.
-/

namespace JabinWang
open MeasureTheory
open scoped ContDiff

variable {d : ℕ} {f g : ℝ × Cell d → ℝ}

private theorem integrable_weak_pair
    (hf : LocallyIntegrable f (cellTimeVolume d)) (hg : LocallyIntegrable g (cellTimeVolume d))
    {ψ : ℝ × Cell d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (v : ℝ × Cell d) :
    Integrable (fun z => f z * fderiv ℝ ψ z v) (cellTimeVolume d) ∧
      Integrable (fun z => g z * ψ z) (cellTimeVolume d) := by
  have hd : Continuous (fun z => fderiv ℝ ψ z v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ⟨hf.integrable_smul_right_of_hasCompactSupport hd (hs.fderiv_apply ℝ v),
    hg.integrable_smul_right_of_hasCompactSupport hψ.continuous hs⟩

/-- An almost-everywhere family of spatial weak derivative identities
gives the corresponding space-time derivative. -/
theorem weakPartial_space_of_slices {j : Fin d}
    (hf : LocallyIntegrable f (cellTimeVolume d)) (hg : LocallyIntegrable g (cellTimeVolume d))
    (h : ∀ᵐ s ∂volume, WeakPartial volume (fun x => f (s, x)) (fun x => g (s, x))
      (Pi.single j 1)) :
    WeakPartial (cellTimeVolume d) f g (spaceAxis j) := by
  intro ψ hψ hs
  obtain ⟨hi, hj⟩ := integrable_weak_pair hf hg hψ hs (spaceAxis j)
  rw [integral_prod _ hi, integral_prod _ hj, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with s hslice
  have hc : IsCompact (tsupport ψ) := hs
  have hcs : HasCompactSupport (fun x => ψ (s, x)) :=
    HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
      (fun x hx => ⟨(s, x), subset_tsupport ψ hx, rfl⟩)
  have hd (x : Cell d) : fderiv ℝ (fun y => ψ (s, y)) x (Pi.single j 1) =
      fderiv ℝ ψ (s, x) (spaceAxis j) := by
    have ha := (hψ.differentiable (by simp) (s, x)).hasFDerivAt
    have hb : HasFDerivAt (fun y => ψ (s, y))
        ((fderiv ℝ ψ (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Cell d))) x :=
      ha.comp x (hasFDerivAt_prodMk_right s x)
    rw [hb.fderiv]
    rfl
  have he := hslice (fun x => ψ (s, x)) (hψ.comp (contDiff_const.prodMk contDiff_id)) hcs
  simp_rw [hd] at he
  exact he

/-- Scalar distributional time derivatives along almost every spatial
fiber yield the weak derivative along the time axis. -/
theorem weakPartial_time_of_slices
    (hf : LocallyIntegrable f (cellTimeVolume d)) (hg : LocallyIntegrable g (cellTimeVolume d))
    (h : ∀ᵐ x ∂(volume : Measure (Cell d)), ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → (∫ s, f (s, x) * deriv ψ s) = -∫ s, g (s, x) * ψ s) :
    WeakPartial (cellTimeVolume d) f g (1, 0) := by
  intro ψ hψ hs
  obtain ⟨hi, hj⟩ := integrable_weak_pair hf hg hψ hs (1, 0)
  rw [integral_prod_symm _ hi, integral_prod_symm _ hj, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with x hslice
  have hc : IsCompact (tsupport ψ) := hs
  have hcs : HasCompactSupport (fun s => ψ (s, x)) :=
    HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
      (fun s hs => ⟨(s, x), subset_tsupport ψ hs, rfl⟩)
  have hd (s : ℝ) : deriv (fun q => ψ (q, x)) s = fderiv ℝ ψ (s, x) (1, 0) := by
    have ha := (hψ.differentiable (by simp) (s, x)).hasFDerivAt
    have hb : HasFDerivAt (fun q => ψ (q, x))
        ((fderiv ℝ ψ (s, x)).comp (ContinuousLinearMap.inl ℝ ℝ (Cell d))) s :=
      ha.comp s (hasFDerivAt_prodMk_left s x)
    rw [deriv, hb.fderiv]
    rfl
  have he := hslice (fun s => ψ (s, x)) (hψ.comp (contDiff_id.prodMk contDiff_const)) hcs
  simp_rw [hd] at he
  exact he

end JabinWang
