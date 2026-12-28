import JabinWang.ShearLogEntropy
import JabinWang.ShearGeneralMoment

/-!
# A uniform occupation estimate from translated logarithmic tests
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

variable {θ : ℝ} {c : Cell m}

theorem lap_shift (c : Cell m) (u : Cell m → ℝ) (y : Cell m) :
    lap (fun x => u (x + c)) y = lap u (y + c) := by
  simp only [lap, cellPartial_shift]

def occupationCost (p : State N m → ℝ) (σ T : ℝ) :=
  T + logCost p / (σ * k ^ 2)

/-- The singularity may be placed at any point. The same estimate
controls an inverse square in transverse dimension above two and an
approximate point mass in transverse dimension two. -/
theorem log_budget (hm : 1 < m) (he : Orthonormal ℝ e) (hk : Parallel κ)
    {f : Cell (m+1) → ℝ} (h : Proposition1Solution p ρ w e (field e g) f κ θ σ T)
    (hp : FiniteEntropyDensity (base N m) p) (hT : 0 ≤ T) (hσ : 0 < σ)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hu : PeriodicTest u)
    (hl : ∀ y, u y - 1 ≤ source δ 0 y) (i : Fin N) (c : Cell m) :
    (∫ y, u (y + c) ∂visit ρ T i) ≤ occupationCost p σ T := by
  let μ := particleLaw (base N m) ρ T
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg h.mass
  let v := fun z : Slab N m => u (observe i z.2 + c)
  have hv : Integrable v μ := continuous_particle_integrable
    ((hu.shift c).1.continuous.comp ((observe i).continuous.comp continuous_snd))
  have hi := (hv.sub (integrable_const (1:ℝ))).const_mul (σ * k ^ 2)
  have ht := (logBarrier_test m hδ.1).shift c
  have hpos : 0 < σ * k ^ 2 := mul_pos hσ (sq_pos_of_pos k_pos)
  have hb := budget he hk (h.equation_at T (right_mem_Icc.mpr hT))
    (ae_of_all _ (h.nonneg T)) ht (fun _ => logBarrier_nonneg hδ _)
    (η := fun _ => 1) contDiff_const rfl zero_le_one i hi (ae_of_all _ fun z => by
      simp only [Pi.sub_apply, v, heat, deriv_const', mul_zero, zero_add, mul_one, lap_shift,
        ← mul_neg, logBarrier_source hδ.1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl _) hpos.le)
  have hh := hb.trans ((integral_congr_ae (h.initial_law.mul
    (ae_eq_refl (fun x => logBarrier δ (observe i x + c))))).trans_le
      (log_pairing hm hp hδ.1 i c))
  simp only [Pi.sub_apply] at hh
  rw [integral_const_mul, integral_sub hv (integrable_const _), integral_const,
    measureReal_def, particleLaw_mass h.measurable h.nonneg h.mass, ENNReal.toReal_ofReal hT,
    smul_eq_mul, mul_one] at hh
  rw [occupationCost, visit_integral ρ T i (hu.shift c).1.continuous.measurable, add_comm T,
    ← sub_le_iff_le_add, le_div_iff₀ hpos, mul_comm _ (σ * k ^ 2)]
  exact hh

end

end Shear

end JabinWang
