import JabinWang.ShearTrace

/-!
# Small divergence-free drifts with an inverse power singularity
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {q t : ℝ}

def profile (t a : ℝ) (x : Cell m) := t * power a x

theorem profile_measurable (m : ℕ) (t a : ℝ) : Measurable (profile (m := m) t a) :=
  (power_measurable m a).const_mul _

theorem profile_divergence (hm : 0 < m) (hd : a < m) (he : Orthonormal ℝ e) (t : ℝ) :
    BoundedDivergence (field e (profile t a)) 0 e :=
  divergence he (profile_measurable m t a)
    (fun z y => congrArg (t * ·) (power_periodic a z y))
    ((power_integrable hm hd).const_mul _)

theorem profile_dominates (m : ℕ) (ht : 0 < t) (a : ℝ) :
    Dominates (profile (m := m) t a) a := by
  refine ⟨t⁻¹,ae_of_all _ fun y => ?_⟩
  rw [profile,Real.norm_of_nonneg (mul_nonneg ht.le (power_nonneg _ _)),le_inv_mul_iff₀ ht]
  exact le_add_of_nonneg_left zero_le_one

theorem power_field_mem (hm : 0 < m) (he : Orthonormal ℝ e) (hq : 0 < q)
    (ha : a * q < m) :
    MemLp (field e (power a)) (ENNReal.ofReal q) (torusVolume (m+1)) := by
  have hF : StronglyMeasurable (field e (power a)) :=
    ((power_measurable m a).comp (transverse_preserving m).measurable).stronglyMeasurable.smul
      stronglyMeasurable_const
  apply (integrable_norm_rpow_iff hF.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hq.le]
  refine ((transverse_preserving m).integrable_comp_of_integrable (power_integrable hm ha)).congr
    (ae_of_all _ fun x => ?_)
  simp only [Function.comp_apply,norm_field he,Real.norm_of_nonneg (power_nonneg _ _)]
  rw [power,power,← neg_mul,Real.rpow_mul (radius_nonneg _)]

theorem field_scale (e : Fin (m+1) → E) (t a : ℝ) :
    field e (profile t a) = t • field e (power a) := by
  funext x
  simp only [field,profile,Pi.smul_apply,smul_smul]

theorem small (hm : 0 < m) (he : Orthonormal ℝ e) (hq : 0 < q) (ha : a * q < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧
      eLpNorm (field e (profile t a)) (ENNReal.ofReal q) (torusVolume (m+1)) <
        ENNReal.ofReal ε := by
  let A := eLpNorm (field e (power a)) (ENNReal.ofReal q) (torusVolume (m+1))
  have hA : A ≠ ⊤ := (power_field_mem hm he hq ha).eLpNorm_lt_top.ne
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have hv := ENNReal.Tendsto.mul ht (Or.inr hA) (tendsto_const_nhds (x := A))
    (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at hv
  have hx : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',htA⟩ := (hx.and
    (hv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists
  refine ⟨t,ht',?_⟩
  rw [field_scale,eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,abs_of_pos (show 0 < t from ht')]
  exact htA

end

end Shear

end JabinWang
