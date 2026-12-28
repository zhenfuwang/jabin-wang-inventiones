import JabinWang.ShearModes
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Finite measures on the torus are determined by their Fourier moments
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

open UnitAddTorus

abbrev Cycle (m : ℕ) := UnitAddTorus (Fin m)

def integrate (μ : Measure (Cycle m)) [IsFiniteMeasure μ] :
    C(Cycle m, ℂ) →L[ℂ] ℂ := by
  let L : C(Cycle m, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ y, f y ∂μ
    map_add' := fun f g => integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' := fun c f => integral_smul c f
  }
  exact L.mkContinuous (μ.real univ) fun f =>
    (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ f.norm_coe_le_norm)).trans_eq
      (mul_comm _ _)

theorem measure_fourier {μ ν : Measure (Cycle m)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n, (∫ y, mFourier n y ∂μ) = ∫ y, mFourier n y ∂ν) : μ = ν := by
  have he : integrate μ = integrate ν := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_mFourier_closure_eq_top) ?_
    rintro _ ⟨n,rfl⟩
    exact h n
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Cycle m, ℂ) :=
    ⟨fun y => (f y : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have hh : (∫ y, (f y : ℂ) ∂μ) = ∫ y, (f y : ℂ) ∂ν :=
    DFunLike.congr_fun he g
  rw [integral_complex_ofReal,integral_complex_ofReal] at hh
  exact Complex.ofReal_injective hh

def wrap (y : Cell m) : Cycle m := fun j => (y j : UnitAddCircle)

def unwrap (z : Cycle m) : Cell m :=
  fun j => (AddCircle.measurableEquivIco 1 0 (z j)).val

theorem wrap_continuous (m : ℕ) : Continuous (wrap (m := m)) :=
  continuous_pi fun j => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply j)

theorem unwrap_measurable (m : ℕ) : Measurable (unwrap (m := m)) :=
  measurable_pi_lambda _ fun j => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply j))

theorem unwrap_wrap {y : Cell m} (hy : y ∈ testCell m) : unwrap (wrap y) = y := by
  funext j
  let x : Ico (0 : ℝ) (0+1) := ⟨y j,by simpa using hy j (mem_univ j)⟩
  exact congrArg Subtype.val ((AddCircle.measurableEquivIco 1 0).apply_symm_apply x)

theorem fourier_wrap (n : Fin m → ℤ) (y : Cell m) :
    mFourier n (wrap y) = (waveC n y : ℂ) + (waveS n y : ℂ) * Complex.I := by
  have hh : mFourier n (wrap y) = Complex.exp ((phase n y : ℂ) * Complex.I) := by
    simp only [mFourier,ContinuousMap.coe_mk,wrap,fourier_coe_apply,
      phase_apply,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold frequency k
    push_cast
    ring_nf
  rw [hh,Complex.exp_mul_I,waveC,waveS,Complex.ofReal_cos,Complex.ofReal_sin]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {f : X → Cell m} {g : Y → Cell m}

theorem lift_cycle (hf : Measurable f) (ha : ∀ᵐ x ∂μ, f x ∈ testCell m) :
    (μ.map (wrap ∘ f)).map unwrap = μ.map f := by
  rw [Measure.map_map (unwrap_measurable m) ((wrap_continuous m).measurable.comp hf)]
  exact Measure.map_congr (ha.mono fun _ hx => unwrap_wrap hx)

theorem integral_wave [IsFiniteMeasure μ] (hf : Measurable f) (n : Fin m → ℤ) :
    (∫ y, mFourier n y ∂μ.map (wrap ∘ f)) =
      (↑(∫ x, waveC n (f x) ∂μ) : ℂ) + (↑(∫ x, waveS n (f x) ∂μ) : ℂ) * Complex.I := by
  rw [integral_map ((wrap_continuous m).measurable.comp hf).aemeasurable
    (mFourier n).continuous.aestronglyMeasurable]
  have hi {u : Cell m → ℝ} (hu : PeriodicTest u) :
      Integrable (fun x => (u (f x) : ℂ)) μ := by
    obtain ⟨C,hC⟩ := hu.bounded
    exact Integrable.of_bound
      (Complex.continuous_ofReal.measurable.comp (hu.1.continuous.measurable.comp hf)).aestronglyMeasurable
      C (ae_of_all _ fun _ => (Complex.norm_real _).trans_le (hC _))
  simp only [Function.comp_apply,fourier_wrap]
  rw [integral_add (hi (waveC_test n)) ((hi (waveS_test n)).mul_const _),integral_mul_const,
    integral_complex_ofReal,integral_complex_ofReal]

theorem map_eq_of_waves [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Measurable f) (hg : Measurable g)
    (ha : ∀ᵐ x ∂μ, f x ∈ testCell m) (hb : ∀ᵐ y ∂ν, g y ∈ testCell m)
    (hc : ∀ n, (∫ x, waveC n (f x) ∂μ) = ∫ y, waveC n (g y) ∂ν)
    (hs : ∀ n, (∫ x, waveS n (f x) ∂μ) = ∫ y, waveS n (g y) ∂ν) :
    μ.map f = ν.map g := by
  rw [← lift_cycle hf ha,← lift_cycle hg hb]
  refine congrArg (fun M : Measure (Cycle m) => M.map unwrap) (measure_fourier fun n => ?_)
  rw [integral_wave hf,integral_wave hg,hc,hs]

end

end Shear

end JabinWang
