import JabinWang.TaylorGreenPressure
import JabinWang.FluidParticles

/-!
# A positive Taylor–Green density and its vorticity equation with explicit circulation
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}

theorem equation4 (σ : ℝ) (hT : 0 < T) :
    Equation4 1 (Function.curry (vorticity σ)) σ T := by
  rw [← curl_velocity]
  exact (equation5 σ T).weak_vorticity (velocity_smooth σ) (smooth_pressure σ)
    hT (fun s _ => mean_velocity σ s)

def circulation : ℝ := 4 * k

def scale : ℝ := circulation⁻¹

theorem circulation_pos : 0 < circulation := mul_pos (by norm_num) k_pos

theorem circulation_eq : circulation = 8 * Real.pi := by rw [circulation, Waves.k]; ring

theorem scale_pos : 0 < scale := inv_pos.mpr circulation_pos

theorem scale_mul : scale * circulation = 1 := inv_mul_cancel₀ circulation_pos.ne'

/-- Add unit background after scaling the vorticity by 1/(8π). -/
def density (σ : ℝ) := affine scale 1 (Function.curry (vorticity σ))

theorem density_eq (σ t : ℝ) (x : Cell 2) :
    density σ t x = 1 + amplitude σ (t,x) * (Waves.sine 0 x * Waves.sine 1 x) / 2 := by
  have hk := k_pos
  simp only [density, affine, scale, circulation, Function.curry, vorticity, ss, sine,
    Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem initial (σ : ℝ) (x : Cell 2) :
    density σ 0 x = 1 + Waves.sine 0 x * Waves.sine 1 x / 2 := by
  simp [density_eq, amplitude]

theorem bounds (hσ : 0 ≤ σ) (ht : 0 ≤ t) (x : Cell 2) :
    1 / 2 ≤ density σ t x ∧ density σ t x ≤ 3 / 2 := by
  have hm : |amplitude σ (t,x) * (Waves.sine 0 x * Waves.sine 1 x)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (amplitude_pos _ _), abs_mul]
    exact (mul_le_of_le_one_right (amplitude_pos _ _).le
      ((mul_le_of_le_one_right (abs_nonneg _) (Waves.sine_bound 1 x)).trans
        (Waves.sine_bound 0 x))).trans (amplitude_le_one hσ ht)
  rw [density_eq]
  constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2]

theorem mass (σ t : ℝ) : (∫ x, density σ t x ∂torusVolume 2) = 1 := by
  have hm : (∫ x, vorticity σ (t,x) ∂torusVolume 2) = 0 := mean_vorticity σ t
  simp only [density, affine, Function.curry]
  rw [integral_add (((vorticity_smooth σ).slice t).integrable.const_mul _) (integrable_const _),
    integral_const_mul]
  simp [hm]

theorem density_smooth (σ : ℝ) : Smooth (Function.uncurry (density σ)) :=
  ((vorticity_smooth σ).smul scale).add (Smooth.constant 1)

theorem reference (hσ : 0 ≤ σ) (T : ℝ) : SmoothReference (density σ) T (1/2) :=
  ⟨(density_smooth σ).1, fun s => ((density_smooth σ).slice s).2,
    fun _ hs x => (bounds hσ hs.1 x).1, fun s _ => mass σ s⟩

theorem density_equation (σ : ℝ) (hT : 0 < T) :
    Equation4 circulation (density σ) σ T := by
  have h := (vorticity_smooth σ).signed_data T
  obtain ⟨_,_,hs⟩ := h.slices
  exact equation4_affine hT.le h.measurable h.initial hs scale 1
    (scale_mul.symm ▸ equation4 σ hT)

theorem density_flow (σ t : ℝ) (i : Fin 2) (x : Cell 2) :
    flow circulation (density σ t) i x = velocity σ i (t,x) := by
  rw [density, flow_affine, scale_mul]
  exact flow_eq σ t i x

end

end TaylorGreen

end JabinWang
