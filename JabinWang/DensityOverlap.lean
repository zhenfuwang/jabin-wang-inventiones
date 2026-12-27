import JabinWang.TransportPlan
import JabinWang.ProductDensity
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith

/-!
# Coupling the common part of two densities

Two laws with densities f and g share the density min(f,g). The
remaining mass on each side is exactly half the L¹ distance. The
decomposition survives an arbitrary measurable observation, including
the passage from a fundamental cell to the torus.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {f g : X → ℝ}

noncomputable def lawOfDensity (m : Measure X) (f : X → ℝ) : Measure X :=
  m.withDensity (fun x => ENNReal.ofReal (f x))

theorem lawOfDensity_mass (hi : Integrable f m) (hf : ∀ᵐ x ∂m, 0 ≤ f x) :
    lawOfDensity m f univ = ENNReal.ofReal (∫ x, f x ∂m) := by
  rw [lawOfDensity, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hf]

theorem lawOfDensity_probability (hf : ∀ᵐ x ∂m, 0 ≤ f x) (hm : ∫ x, f x ∂m = 1) :
    IsProbabilityMeasure (lawOfDensity m f) :=
  ⟨by rw [lawOfDensity_mass (integrable_of_integral_eq_one hm) hf, hm, ENNReal.ofReal_one]⟩

theorem lawOfDensity_split (hg : Measurable g) (h : ∀ᵐ x ∂m, 0 ≤ g x ∧ g x ≤ f x) :
    lawOfDensity m f = lawOfDensity m g + lawOfDensity m (f - g) := by
  unfold lawOfDensity
  rw [← withDensity_add_left hg.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [h] with x hx
  simp only [Pi.add_apply, Pi.sub_apply, ← ENNReal.ofReal_add hx.1 (sub_nonneg.mpr hx.2),
    add_sub_cancel]

/-- The excess masses are equal, finite, and exactly the total variation distance. -/
theorem density_overlap (hf : ∀ᵐ x ∂m, 0 ≤ f x) (hg : ∀ᵐ x ∂m, 0 ≤ g x)
    (hfm : ∫ x, f x ∂m = 1) (hgm : ∫ x, g x ∂m = 1)
    (hMf : Measurable f) (hMg : Measurable g) :
    ∃ τ μ ν : Measure X, lawOfDensity m f = τ + μ ∧ lawOfDensity m g = τ + ν ∧
      μ univ = ν univ ∧ μ univ = eLpNorm (f - g) 1 m / 2 ∧ μ univ < ∞ := by
  let l := fun x => min (f x) (g x)
  have hMl : Measurable l := hMf.min hMg
  have hl : ∀ᵐ x ∂m, 0 ≤ l x := by
    filter_upwards [hf, hg] with x hx hy using le_min hx hy
  have hli : Integrable l m := (integrable_of_integral_eq_one hfm).inf
    (integrable_of_integral_eq_one hgm)
  have hf' : ∀ᵐ x ∂m, 0 ≤ (f - l) x := ae_of_all _ fun _ => sub_nonneg.mpr (min_le_left _ _)
  have hg' : ∀ᵐ x ∂m, 0 ≤ (g - l) x := ae_of_all _ fun _ => sub_nonneg.mpr (min_le_right _ _)
  have hfi := integrable_of_integral_eq_one hfm
  have hgi := integrable_of_integral_eq_one hgm
  have he : (∫ x, (f - l) x ∂m) = ∫ x, (g - l) x ∂m := by
    simp only [Pi.sub_apply, integral_sub hfi hli, integral_sub hgi hli, hfm, hgm]
  have hd : (∫ x, ‖(f - g) x‖ ∂m) / 2 = ∫ x, (f - l) x ∂m := by
    have heq : (∫ x, ‖(f - g) x‖ ∂m) = (∫ x, (f - l) x ∂m) + ∫ x, (g - l) x ∂m := by
      rw [← integral_add (hfi.sub hli) (hgi.sub hli)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [Pi.sub_apply, Real.norm_eq_abs, l]
      rcases le_total (f x) (g x) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
        ring
    linarith only [heq, he]
  refine ⟨_, _, _, lawOfDensity_split hMl (hl.mono fun _ hx => ⟨hx, min_le_left _ _⟩),
    lawOfDensity_split hMl (hl.mono fun _ hx => ⟨hx, min_le_right _ _⟩), ?_, ?_, ?_⟩
  · rw [lawOfDensity_mass (hfi.sub hli) hf', lawOfDensity_mass (hgi.sub hli) hg', he]
  · rw [lawOfDensity_mass (hfi.sub hli) hf', ← hd, ENNReal.ofReal_div_of_pos (by norm_num),
      eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hfi.sub hgi)]
    norm_num
  · rw [lawOfDensity_mass (hfi.sub hli) hf']
    exact ENNReal.ofReal_lt_top

variable {Y : Type*} [MeasurableSpace Y] [PseudoEMetricSpace Y]
  [OpensMeasurableSpace Y] [SecondCountableTopology Y] {j : X → Y} {p : ℝ} {D : ℝ≥0∞}

/-- An observation with range of diameter at most D costs at most D per unit of excess mass. -/
theorem wasserstein_density_map_le (hj : Measurable j) (hp : 0 < p)
    (hd : ∀ x y : Y, edist x y ≤ D) (hf : ∀ᵐ x ∂m, 0 ≤ f x) (hg : ∀ᵐ x ∂m, 0 ≤ g x)
    (hfm : ∫ x, f x ∂m = 1) (hgm : ∫ x, g x ∂m = 1)
    (hMf : Measurable f) (hMg : Measurable g) :
    wasserstein p ((lawOfDensity m f).map j) ((lawOfDensity m g).map j) ≤
      D * (eLpNorm (f - g) 1 m / 2) ^ (1 / p) := by
  obtain ⟨τ, μ, ν, hf', hg', he, hx, ht⟩ := density_overlap hf hg hfm hgm hMf hMg
  haveI : IsFiniteMeasure μ := ⟨ht⟩
  haveI : IsFiniteMeasure ν := ⟨he ▸ ht⟩
  have hm (σ : Measure X) : σ.map j univ = σ univ := by
    rw [Measure.map_apply hj MeasurableSet.univ, preimage_univ]
  rw [hf', hg', Measure.map_add _ _ hj, Measure.map_add _ _ hj, ← hx, ← hm μ]
  exact wasserstein_common_le _ (by rw [hm, hm, he]) hp hd

end JabinWang
