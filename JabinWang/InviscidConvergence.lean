import JabinWang.InviscidParts

/-!
# Continuity of the first-order particle pairing

Uniformly bounded gradients may converge almost everywhere on the
time-position slab. Both the particle law and the unweighted measure
used for the weak gradient see the same null sets in each coordinate.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter Finset
open scoped RealInnerProductSpace Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {s t C : ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

noncomputable abbrev cellSlab (d : ℕ) (t : ℝ) :=
  (volume.restrict (Icc (0 : ℝ) t)).prod (torusVolume d)

structure RegularGradient (g : ℝ → Fin d → Cell d → ℝ) (C t : ℝ) : Prop where
  measurable : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2)
  bound : ∀ q ∈ Icc 0 t, ∀ j x, |g q j x| ≤ C

structure GradientLimit (u : ℕ → ℝ → Fin d → Cell d → ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) (C t : ℝ) : Prop where
  seq : ∀ n, RegularGradient (u n) C t
  limit : RegularGradient g C t
  tendsto : ∀ᵐ z ∂cellSlab d t, ∀ j, Tendsto (fun n => u n z.1 j z.2) atTop (𝓝 (g z.1 j z.2))

theorem RegularGradient.norm (h : RegularGradient g C t) (he : Orthonormal ℝ e)
    {z : ℝ × Cell d} (hz : z.1 ∈ Icc 0 t) :
    ‖gradientVector e g z‖ ≤ d * C := by
  refine (norm_sum_le univ (fun j => g z.1 j z.2 • e j)).trans ?_
  have hl (j : Fin d) (_ : j ∈ Finset.univ) : ‖g z.1 j z.2 • e j‖ ≤ C := by
    rw [norm_smul, he.norm_eq_one j, mul_one, Real.norm_eq_abs]
    exact h.bound z.1 hz j z.2
  simpa using Finset.sum_le_sum hl

theorem RegularGradient.score (h : RegularGradient g C t) (he : Orthonormal ℝ e) :
    ScoreBound e g (d * C) t :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ hs _ => h.norm he hs

theorem gradient_tendsto (e : Fin d → E) {z : ℝ × Cell d}
    (h : ∀ j, Tendsto (fun n => u n z.1 j z.2) atTop (𝓝 (g z.1 j z.2))) :
    Tendsto (fun n => gradientVector e (u n) z) atTop (𝓝 (gradientVector e g z)) :=
  tendsto_finset_sum univ fun j _ => (h j).smul tendsto_const_nhds

theorem config_ae_cell {P : ℝ × Cell d → Prop} (hs : s ≤ t)
    (h : ∀ᵐ z ∂cellSlab d t, P z) (i : Fin N) :
    ∀ᵐ z ∂configurationMeasure (torusVolume d) N s, P (timePosition i z) := by
  let m := volume.restrict (Ioc (0 : ℝ) s)
  have ha : m ≪ volume.restrict (Icc 0 t) :=
    (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs))
      (le_refl _)).absolutelyContinuous
  have hπ : MeasurePreserving (timePosition i) (m.prod (jointVolume N d)) (m.prod (torusVolume d)) :=
    (MeasurePreserving.id m).prod (measurePreserving_eval (fun _ : Fin N => torusVolume d) i)
  exact hπ.quasiMeasurePreserving.ae ((ha.prod Measure.AbsolutelyContinuous.rfl).ae_le h)

theorem GradientLimit.action (h : GradientLimit u g C t)
    (hs : s ≤ t) (hg : GradientSlab ρ w e s) :
    Tendsto (fun n => gradientAction w e (u n) s) atTop (𝓝 (gradientAction w e g s)) := by
  let m := configurationMeasure (torusVolume d) N s
  have ht : ∀ᵐ z ∂m, z.1 ∈ Icc 0 t :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      fun _ hq => Icc_subset_Icc_right hs (Ioc_subset_Icc_self hq))
  refine tendsto_finset_sum univ fun i _ => tendsto_finset_sum univ fun j _ => ?_
  have hπ : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  let b := fun z => ⟪w i z, e j⟫
  have hi : Integrable b m := (hg.data i).gradient.inner_const (e j)
  refine tendsto_integral_of_dominated_convergence (fun z => ‖b z‖ * C)
    (fun n => hi.aestronglyMeasurable.mul
      (((h.seq n).measurable j).comp hπ).aestronglyMeasurable) (hi.norm.mul_const C) ?_ ?_
  · intro n
    filter_upwards [ht] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((h.seq n).bound z.1 hz j _) (norm_nonneg _)
  · filter_upwards [config_ae_cell hs h.tendsto i] with z hz
    exact tendsto_const_nhds.mul (hz j)

end JabinWang.Inviscid
