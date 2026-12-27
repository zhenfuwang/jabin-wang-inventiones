import Checks.SharpProfile
import Checks.TangentialKernel
import JabinWang.Corollary1

/-!
# The entropy solution used to test the rate in Corollary 1

The same line distribution, singular shear, uniform reference and
diffusivity serve every particle count. Only the initial law changes.
-/

namespace JabinWang.Checks.SharpHeat
open MeasureTheory Set Real
open scoped ENNReal

variable {N : ℕ} {t s : ℝ}

noncomputable def particles (t : ℝ) (N : ℕ) := MovingDensity.law (tensor N (profile N)) t

theorem particles_eq (hN : 0 < N) (hs : s ∈ Icc 0 t) :
    particles t N s = productDensity N (tilt (cosinePotential 1) (amplitude N s)) := by
  rw [particles, MovingDensity.law_eq _ hs, tensor, profile_eq hN s]

theorem exchangeable (t : ℝ) (N : ℕ) : ExchangeableOn (particles t N) t :=
  ae_of_all _ fun _ => productDensity_exchangeable _ _ _

theorem initial (ht : 0 ≤ t) (N : ℕ) (hN : 0 < N) :
    particleKL (torusVolume 2) (particles t N 0) (fun _ => 1) ≤
      ENNReal.ofReal (1 / 8 / N) := by
  rw [particles_eq hN (left_mem_Icc.mpr ht)]
  apply le_trans (cosine_mode.tilt_entropy (amplitude_pos hN 0).le
    (amplitude_le hN le_rfl) hN)
  rw [amplitude_square]
  exact le_of_eq (by congr 1; ring)

theorem tangent (hN : 0 < N) (t s : ℝ) : TangentialKernel lineKernel (particles t N s) := by
  intro j
  by_cases hj : j = 0
  · subst j
    right
    intro i x
    let u := min t (max 0 s)
    change jointPartial i 0 (productDensity N (profile N u)) x = 0
    rw [(product_partials ((smooth hN t).slice u) x i 0).1,
      show cellPartial 0 (profile N u) = 0 from heat_horizontal _ _, Pi.zero_apply, zero_mul]
  · left
    simp [lineKernel, hj]

theorem solution (ht : 0 < t) (N : ℕ) (hN : 0 < N) :
    EntropySolution (particles t N) shearBasis (shearField singularProfile) 0 lineKernel 1 t := by
  have hr := smooth hN t
  have hm := moving_tensor hr (by norm_num) N
  have hF := (singularShear_current N).1
  have hi := hm.interior ht.le shearBasis_orthonormal hF (tensor_equation hr (equation N t) N)
  have hh := add_tangential_kernel lineKernel_solenoidal lineKernel_mem shearBasis_orthonormal
    (hm.density ht.le) (tangent hN t) hi
  exact ⟨_, (hh.weak ht.le).compact ht zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem hF.measurable⟩

end JabinWang.Checks.SharpHeat
