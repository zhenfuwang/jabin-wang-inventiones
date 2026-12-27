import Checks.SharpGradientTest

/-!
# Lower bounds for the spatial derivative error

The comparison uses a positive interval of times. It applies to any
gradient representative in Definition 2, even after projection onto
an arbitrary ordered set of labels.
-/

namespace JabinWang.Checks.SharpHeat
open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

variable {N k : ℕ} {t s b : ℝ}
  {ρ q : ℝ → (Fin k → Cell 2) → ℝ}
  {w u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem wave_lower (hg : JointGradient ρ w shearBasis s)
    (hg' : JointGradient q u shearBasis s)
    (hp : ρ s = productDensity k (tilt (cosinePotential 1) b))
    (hq : q s = productDensity k (fun _ => 1))
    (i : Fin k)
    (hw : Integrable (fun x => w i (s, x)) (Measure.pi fun _ => torusVolume 2))
    (hu : Integrable (fun x => u i (s, x)) (Measure.pi fun _ => torusVolume 2)) :
    π * b ≤ ∫ x, ‖w i (s, x) - u i (s, x)‖ ∂Measure.pi fun _ => torusVolume 2 := by
  have hq' : q s = productDensity k (tilt (cosinePotential 1) 0) := by
    rw [hq, show tilt (cosinePotential (1 : Fin 2)) 0 = fun _ => 1 by funext x; simp [tilt]]
  have hb := (wave_test i).observable
  have he : (∫ x, ⟪w i (s, x) - u i (s, x), shearBasis 1⟫ * wave i x
      ∂Measure.pi fun _ => torusVolume 2) = -(π * b) := by
    simp_rw [inner_sub_left, sub_mul]
    rw [integral_sub (hb.weighted (hw.inner_const (𝕜 := ℝ) _))
      (hb.weighted (hu.inner_const (𝕜 := ℝ) _)), wave_moment hg hp, wave_moment hg' hq']
    simp
  refine (le_abs_self _).trans ?_
  rw [← abs_neg (π * b), ← he, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw.sub hu).norm (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (wave i x)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)).trans ?_
  simpa only [shearBasis_orthonormal.norm_eq_one, mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) (w i (s, x) - u i (s, x)) (shearBasis 1)

theorem slab_lower (ht : 0 < t) (hn : 0 < N) (a : Fin k ↪ Fin N)
    {v : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
    (hw : GradientSlab (particles t N) v shearBasis t)
    (hu : GradientSlab (tensorFlow k (fun _ _ => 1)) u shearBasis t) (i : Fin k) :
    ENNReal.ofReal (t * π * heatAmplitude 1 t / √N) ≤
      eLpNorm (marginalGradient (torusVolume 2) a v i - u i)
        1 (configurationMeasure (torusVolume 2) k t) := by
  have hm := hw.project a
  have hi := (hm.data i).gradient
  have hj := (hu.data i).gradient
  have he : t * π * heatAmplitude 1 t / √N = t * (π * amplitude N t) := by
    unfold amplitude
    ring
  rw [he, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hi.sub hj)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_prod _ (hi.sub hj).norm]
  refine (time_integral_const ht.le _).symm.le.trans
    (integral_mono_ae (integrable_const _) (hi.sub hj).norm.integral_prod_left ?_)
  have hw' := hi.prod_right_ae
  have hu' := hj.prod_right_ae
  rw [restrict_Ioc_eq_restrict_Icc] at hw' hu' ⊢
  filter_upwards [hm.slices, hu.slices, hw', hu', ae_restrict_mem measurableSet_Icc]
    with s hg hg' hw'' hu'' hs
  have hp : marginalFlow (torusVolume 2) a (particles t N) s =
      productDensity k (tilt (cosinePotential 1) (amplitude N s)) := by
    rw [marginalFlow, particles_eq hn hs, marginalDensity_product a (cosine_mode.tilt_mass _)]
  exact (mul_le_mul_of_nonneg_left (amplitude_mono N hs.2) Real.pi_pos.le).trans
    (wave_lower hg hg' hp rfl i hw'' hu'')

end JabinWang.Checks.SharpHeat
