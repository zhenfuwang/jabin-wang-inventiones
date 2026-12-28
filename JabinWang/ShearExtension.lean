import JabinWang.ShearSmoothing

/-!
# Extending any finite transverse current to the terminal time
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

theorem visit_apply (hm : Measurable (Function.uncurry ρ)) (s : ℝ) (i : Fin N)
    {A : Set (Cell m)} (hA : MeasurableSet A) :
    visit ρ s i A = ∫⁻ t in Ioc 0 s, site i (ρ t) A := by
  have hf := (readSite_continuous m i).measurable
  have hv := (observe (m := m) i).continuous.measurable
  have hm' : Measurable (fun z : Slab N m => ENNReal.ofReal (ρ z.1 z.2)) := hm.ennreal_ofReal
  rw [visit,Measure.map_apply hf hA,particleLaw,withDensity_apply _ (hf hA),
    ← lintegral_indicator (hf hA),lintegral_prod _ (hm'.indicator (hf hA)).aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [site,Measure.map_apply hv hA,lawOfDensity,withDensity_apply _ (hv hA),
    ← lintegral_indicator (hv hA)]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  change (readSite i ⁻¹' A).indicator (fun z => ENNReal.ofReal (ρ z.1 z.2)) (t,x) = _
  by_cases hx : observe i x ∈ A
  · rw [indicator_of_mem (show (t,x) ∈ readSite i ⁻¹' A from hx),
      indicator_of_mem (show x ∈ observe i ⁻¹' A from hx)]
  rw [indicator_of_notMem (show (t,x) ∉ readSite i ⁻¹' A from hx),
    indicator_of_notMem (show x ∉ observe i ⁻¹' A from hx)]

namespace Spectrum

variable (h : Spectrum ρ σ T)
include h

theorem visit_bound (hσ : 0 < σ) (hs : 0 < s) (hst : s ≤ T) (i : Fin N) :
    visit ρ T i ≤ visit ρ s i +
      ENNReal.ofReal (T - s) • ENNReal.ofReal (gaussianBound m (σ*s)) • torusVolume m := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.add_apply,visit_apply h.measurable T i hA,visit_apply h.measurable s i hA,
    ← Ioc_union_Ioc_eq_Ioc hs.le hst]
  refine (lintegral_union_le _ _ _).trans (add_le_add le_rfl ?_)
  let M := ENNReal.ofReal (gaussianBound m (σ*s)) • torusVolume m
  have ha : ∀ᵐ t ∂volume.restrict (Ioc s T), site i (ρ t) A ≤ M A := by
    have hsub : Ioc s T ⊆ Icc 0 T := fun t ht => ⟨hs.le.trans ht.1.le,ht.2⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (h.smoothing hσ hs i),
      ae_restrict_mem measurableSet_Ioc] with t ht hh
    exact (ht hh.1.le).2.2.2 A
  refine (lintegral_mono_ae ha).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioc,Measure.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem visit_extend (hσ : 0 < σ) (hs : 0 < s) (hst : s ≤ T)
    (hi : Integrable g (torusVolume m)) (i : Fin N)
    (hv : Integrable g (visit ρ s i)) : Integrable g (visit ρ T i) :=
  (hv.add_measure ((hi.smul_measure ENNReal.ofReal_ne_top).smul_measure
    ENNReal.ofReal_ne_top)).mono_measure (h.visit_bound hσ hs hst i)

theorem current_extend (hσ : 0 < σ) (hs : 0 < s) (hst : s ≤ T) (he : Orthonormal ℝ e)
    (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hv : ParticleCurrent ρ (field e g) s) : ParticleCurrent ρ (field e g) T := by
  rw [visit_current _ _ he hg] at hv ⊢
  exact fun i => h.visit_extend hσ hs hst hi i (hv i)

end Spectrum

end

end Shear

end JabinWang
