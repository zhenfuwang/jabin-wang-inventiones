import JabinWang.ShearThreshold
import JabinWang.ShearModel
import JabinWang.ShearInitial
import JabinWang.RandomLabelPairing

/-!
# The initial moment threshold for a randomly placed power singularity
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

open PeriodicFlow

variable {e₀ : OrthonormalBasis (Fin (m+1)) ℝ E} {θ : ℝ}

theorem initial_lifted (hN : 0 < N) (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    Lifted (initial N m b) := by
  have hf := finite hm hb hd
  have hv := randomLabel_integral hN (density_measurable m b) hf.integrable
  exact ⟨randomLabel N (density b),randomLabel_measurable _ (density_measurable m b),
    randomLabel_nonneg (density_nonneg hm hb hd),hv.trans hf.mass,ae_eq_refl _⟩

theorem power_add (hm : 0 < m) (a b : ℝ) :
    (fun y => power b y * power a y) =ᵐ[torusVolume m] power (a + b) := by
  filter_upwards [radius_pos hm] with y hy
  rw [power,power,power,neg_add,rpow_add hy,mul_comm]

theorem density_moment (hm : 0 < m) (a b : ℝ) :
    (fun y => density b y * power a y) =ᵐ[torusVolume m]
      fun y => power (a + b) y / mass m b := by
  filter_upwards [power_add hm a b] with y hy
  rw [density,div_mul_eq_mul_div,hy]

theorem initial_moment_value (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < m)
    (i : Fin N) :
    Integrable (fun x => initial N m b x * power a (observe i x)) (base N m) ∧
    (∫ x, initial N m b x * power a (observe i x) ∂base N m) =
      (mass m (a+b) / mass m b + (N - 1 : ℝ) * mass m a) / N := by
  have hd : b < m := by linarith
  have hf := finite hm hb hd
  have he := density_moment hm a b
  have hi := ((power_integrable hm hab).div_const (mass m b)).congr he.symm
  have hv := randomLabel_pairing (density_measurable m b) hf.integrable (power_measurable m a)
    (power_integrable hm (by linarith : a < m)) hi i
  rw [integral_congr_ae he,integral_div,hf.mass,one_mul] at hv
  have hp := project_measure (N := N) (Fin.succEmb m)
  have hg := (randomLabel_measurable N (density_measurable m b)).mul
    ((power_measurable m a).comp (measurable_pi_apply i))
  exact ⟨hp.integrable_comp_of_integrable hv.1,(integral_preserving hp hg).trans hv.2⟩

theorem initial_moment_iff (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : b < m)
    (i : Fin N) :
    Integrable (fun x => initial N m b x * power a (observe i x)) (base N m) ↔
      a + b < m := by
  refine ⟨fun h => lt_of_not_ge fun h' => ?_,fun h => (initial_moment_value hm ha hb h i).1⟩
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  have hc := inv_pos.mpr (mul_pos hN (mass_pos hm hb hd))
  refine threshold hm h' i hc ?_ h
  filter_upwards [(observe_preserving m i).quasiMeasurePreserving.ae (power_add hm a b)]
    with x hx
  rw [← hx,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (initial_dominates hm hb hd i x) (power_nonneg _ _)

theorem initial_moment (hN : 0 < N) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : b < m) :
    InitialMoment (initial N m b) a ↔ a + b < m :=
  ⟨fun h => (initial_moment_iff hm ha hb hd ⟨0,hN⟩).mp (h _),
    fun h i => (initial_moment_iff hm ha hb hd i).mpr h⟩

/-- The time-zero speed can be infinite well inside the region
where the space-time current exists. -/
theorem initial_speed (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : b < m)
    (ht : 0 < t) (he : Orthonormal ℝ e) (i : Fin N) :
    Integrable (fun x => ‖field e (profile t a) (x i)‖)
      (lawOfDensity (base N m) (initial N m b)) ↔ a + b < m := by
  have hn : ∀ᵐ x ∂base N m, 0 ≤ initial N m b x :=
    ae_of_all _ (randomLabel_nonneg (bias_nonneg hm hb hd))
  rw [density_integrable (initial_measurable N m b) hn,← initial_moment_iff hm ha hb hd i]
  have heq (x : State N m) : initial N m b x * ‖field e (profile t a) (x i)‖ =
      t * (initial N m b x * power a (observe i x)) := by
    rw [norm_field he,profile,Real.norm_of_nonneg (mul_nonneg ht.le (power_nonneg _ _)),
      mul_left_comm]
    rfl
  simp_rw [heq]
  refine ⟨fun h => ?_,fun h => h.const_mul _⟩
  simpa only [inv_mul_cancel_left₀ ht.ne'] using h.const_mul t⁻¹

end

end Shear

end JabinWang
