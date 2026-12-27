import JabinWang.DivergenceSize
import JabinWang.PeriodicParts

/-!
# Smooth perturbations of an external drift

Adding one smooth component keeps the original weak divergence
formulation. If the resulting divergence is continuous, any attained
maximum of its absolute value gives the exact coefficient in Theorem 1.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f g : Cell d → ℝ}

theorem BoundedDivergence.add_component (h : BoundedDivergence F f e)
    (he : Orthonormal ℝ e) (hg : PeriodicTest g) (i : Fin d) :
    BoundedDivergence (fun x => F x + g x • e i) (fun x => f x + cellPartial i g x) e := by
  have hd := hg.partial i
  refine ⟨h.measurable.add (hg.1.continuous.stronglyMeasurable.smul stronglyMeasurable_const),
    fun b x => by simp only [h.periodic b x, hg.2 b x], h.div_measurable.add hd.1.continuous.measurable,
    fun b x => by simp only [h.div_periodic b x, hd.2 b x], h.div_mem.add hd.memLp_top_cell, ?_⟩
  intro φ hφ
  have ha (x : Cell d) : (∑ j, ⟪F x + g x • e i, e j⟫ * cellPartial j φ x) =
      (∑ j, ⟪F x, e j⟫ * cellPartial j φ x) + g x * cellPartial i φ x := by
    simp [inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp he, add_mul,
      sum_add_distrib, ite_mul]
  obtain ⟨hi, hj⟩ := h.divergence _ hφ
  have hk := (hφ.partial i).integrable_mul_right hg.integrable
  simp only [ha, add_mul]
  refine ⟨hi.add hk, ?_⟩
  rw [integral_add (hφ.integrable_mul_right (h.div_mem.integrable le_top))
    (hφ.integrable_mul_right hd.integrable), hj, hg.parts hφ, integral_add hi hk, neg_add]

theorem BoundedDivergence.size_of_max (h : BoundedDivergence F f e)
    (hc : Continuous f) (a : Cell d) (hm : ∀ x, |f x| ≤ |f a|) :
    divergenceSize f = |f a| := by
  apply le_antisymm
  · have hb : ∀ᵐ x ∂torusVolume d, ‖f x‖ ≤ |f a| :=
      ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hm x)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (by simpa using eLpNorm_le_of_ae_bound (p := ∞) hb)).trans_eq
      (ENNReal.toReal_ofReal (abs_nonneg _))
  · have he : (fun x => max |f x| (divergenceSize f)) =ᵐ[volume] fun _ => divergenceSize f :=
      h.distributional.div_bound.mono fun _ hx => max_eq_right hx
    exact max_eq_right_iff.mp (congrFun
      (Measure.eq_of_ae_eq he (hc.abs.max continuous_const) continuous_const) a)

end JabinWang
