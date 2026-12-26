import JabinWang.ConvolutionStability

/-!
# Passing a limit through a time integral of spatial fluxes

A common integrable majorant on the cell bounds all the spatial
integrals. Dominated convergence first applies on each good time slice
and then on the whole time interval.
-/

namespace JabinWang
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff

variable {d : ℕ} {t : ℝ} {A B : ℕ → ℝ → ℝ} {a b : ℝ → ℝ}

/-- A sequence of time functions with a common essential bound. -/
structure BoundedTimeLimit (t : ℝ) (A : ℕ → ℝ → ℝ) (a : ℝ → ℝ) : Prop where
  measurable : ∀ n, Measurable (A n)
  bound : ∃ C, ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ n, ‖A n s‖ ≤ C
  converges : ∀ᵐ s ∂volume.restrict (Icc 0 t), Tendsto (fun n => A n s) atTop (𝓝 (a s))

namespace BoundedTimeLimit

theorem integral (h : BoundedTimeLimit t A a) (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, A n s) atTop (𝓝 (∫ s in (0 : ℝ)..t, a s)) := by
  obtain ⟨C, hc⟩ := h.bound
  simp only [intervalIntegral.integral_of_le ht, restrict_Ioc_eq_restrict_Icc]
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (h.measurable n).aestronglyMeasurable) (integrable_const C)
    (fun n => hc.mono fun _ hs => hs n) h.converges

theorem add (h : BoundedTimeLimit t A a) (h' : BoundedTimeLimit t B b) :
    BoundedTimeLimit t (fun n s => A n s + B n s) (fun s => a s + b s) := by
  obtain ⟨C, hc⟩ := h.bound
  obtain ⟨D, hd⟩ := h'.bound
  refine ⟨fun n => (h.measurable n).add (h'.measurable n), ⟨C + D, ?_⟩, ?_⟩
  · filter_upwards [hc, hd] with s hs hs' using fun n =>
      (norm_add_le _ _).trans (add_le_add (hs n) (hs' n))
  · filter_upwards [h.converges, h'.converges] with s hs hs' using hs.add hs'

theorem const_mul (h : BoundedTimeLimit t A a) (σ : ℝ) :
    BoundedTimeLimit t (fun n s => σ * A n s) (fun s => σ * a s) := by
  obtain ⟨C, hc⟩ := h.bound
  refine ⟨fun n => (h.measurable n).const_mul _, ⟨‖σ‖ * C, ?_⟩,
    h.converges.mono fun _ hs => hs.const_mul σ⟩
  filter_upwards [hc] with s hs
  exact fun n => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hs n) (norm_nonneg _))

theorem sum {F : Fin d → ℕ → ℝ → ℝ} {g : Fin d → ℝ → ℝ}
    (h : ∀ j, BoundedTimeLimit t (F j) (g j)) :
    BoundedTimeLimit t (fun n s => ∑ j, F j n s) (fun s => ∑ j, g j s) := by
  choose C hc using fun j => (h j).bound
  refine ⟨fun n => Finset.measurable_sum _ fun j _ => (h j).measurable n,
    ⟨∑ j, C j, ?_⟩, ?_⟩
  · filter_upwards [ae_all_iff.mpr hc] with s hs using fun n =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => hs j n)
  · filter_upwards [ae_all_iff.mpr (fun j => (h j).converges)] with s hs using
      tendsto_finset_sum _ fun j _ => hs j

theorem spatial {u : ℕ → ℝ × Cell d → ℝ} {v : ℝ × Cell d → ℝ} {g : Cell d → ℝ}
    (hm : ∀ n, Measurable (u n)) (hi : Integrable g (torusVolume d))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d, ∀ n, ‖u n (s, x)‖ ≤ g x)
    (hc : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d,
      Tendsto (fun n => u n (s, x)) atTop (𝓝 (v (s, x)))) :
    BoundedTimeLimit t (fun n s => ∫ x, u n (s, x) ∂torusVolume d)
      (fun s => ∫ x, v (s, x) ∂torusVolume d) := by
  refine ⟨fun n => (hm n).stronglyMeasurable.integral_prod_right'.measurable,
    ⟨∫ x, g x ∂torusVolume d, ?_⟩, ?_⟩
  · filter_upwards [hb] with s hs using fun n =>
      norm_integral_le_of_norm_le hi (hs.mono fun _ hx => hx n)
  · filter_upwards [hb, hc] with s hs hs'
    exact tendsto_integral_of_dominated_convergence g
      (fun n => ((hm n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      hi (fun n => hs.mono fun _ hx => hx n) hs'

end BoundedTimeLimit

theorem continuous_cell_bound {g : ℝ × Cell d → ℝ} (h : Continuous g) (t : ℝ) :
    ∃ C, ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d, ‖g (s, x)‖ ≤ C := by
  obtain ⟨C, hc⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 t ×ˢ Icc (0 : Cell d) 1)).exists_bound_of_continuousOn h.continuousOn
  refine ⟨C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with x hx
  exact hc _ ⟨hs, fun j => (hx j trivial).1, fun j => (hx j trivial).2.le⟩

theorem smooth_cell_partial {φ : ℝ × Cell d → ℝ} (h : ContDiff ℝ ∞ φ) (j : Fin d) :
    ContDiff ℝ ∞ (fun z : ℝ × Cell d => cellPartial j (fun x => φ (z.1, x)) z.2) := by
  have he (s : ℝ) (x : Cell d) : cellPartial j (fun y => φ (s, y)) x = spacePartial j φ (s, x) := by
    have hd := (h.differentiable (by simp) (s, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)
    rw [cellPartial, show fderiv ℝ (fun y => φ (s, y)) x = _ from hd.fderiv]
    rfl
  simp_rw [he]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

end JabinWang
