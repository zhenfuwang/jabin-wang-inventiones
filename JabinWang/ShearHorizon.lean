import JabinWang.ShearAdmissible

/-!
# Independence of the heat criterion from the time horizon
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {q : ℝ → State N m → ℝ}

variable {μ : Measure (Cell m)} [IsProbabilityMeasure μ]

theorem heatDensity_bound (hσ : 0 < σ) (hs : 0 < s) (hst : s ≤ t) (y : Cell m) :
    ‖heatDensity μ σ (t,y)‖ ≤ gaussianBound m (σ*s) := by
  have hb (n) : ‖heatTerm μ σ n (t,y)‖ ≤ heatMultiplier (σ*s) n :=
    (heatTerm_bound _ _ _).trans (multiplier_mono (mul_le_mul_of_nonneg_left hst hσ.le) n)
  have hh := multiplier_summable m (mul_pos hσ hs)
  have hu := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hh
  rw [heatDensity,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hu).trans
    (hu.tsum_le_tsum hb hh))

theorem heatMeasure_mono (hσ : 0 < σ) (hst : s ≤ T) :
    heatMeasure μ σ s ≤ heatMeasure μ σ T := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [heatMeasure_apply hσ s hA,heatMeasure_apply hσ T hA]
  exact lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_right hst) le_rfl) le_rfl

theorem heatMeasure_bound (hσ : 0 < σ) (hs : 0 < s) (hst : s ≤ T) :
    heatMeasure μ σ T ≤ heatMeasure μ σ s +
      ENNReal.ofReal (T - s) • ENNReal.ofReal (gaussianBound m (σ*s)) • torusVolume m := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.add_apply,heatMeasure_apply hσ T hA,heatMeasure_apply hσ s hA,
    ← Ioc_union_Ioc_eq_Ioc hs.le hst]
  refine (lintegral_union_le _ _ _).trans (add_le_add le_rfl ?_)
  let M := ENNReal.ofReal (gaussianBound m (σ*s)) • torusVolume m
  have ha : ∀ᵐ t ∂volume.restrict (Ioc s T),
      lawOfDensity (torusVolume m) (fun y => heatDensity μ σ (t,y)) A ≤ M A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact cell_domination (fun y => (le_abs_self _).trans
      (heatDensity_bound hσ hs ht.1.le y)) A
  refine (lintegral_mono_ae ha).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioc,Measure.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem heatMeasure_extend (hσ : 0 < σ) (hs : 0 < s)
    (hi : Integrable g (torusVolume m)) (hv : Integrable g (heatMeasure μ σ s)) (T : ℝ) :
    Integrable g (heatMeasure μ σ T) := by
  rcases le_total T s with h|h
  · exact hv.mono_measure (heatMeasure_mono hσ h)
  exact (hv.add_measure ((hi.smul_measure ENNReal.ofReal_ne_top).smul_measure
    ENNReal.ofReal_ne_top)).mono_measure (heatMeasure_bound hσ hs h)

end

end Shear

end JabinWang
