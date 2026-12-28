import JabinWang.ShearChargeBall

/-!
# A quadratic ball estimate for the occupation measure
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

open Metric

theorem visit_ac (ρ : ℝ → State N m → ℝ) (T : ℝ) (i : Fin N) :
    visit ρ T i ≪ torusVolume m :=
  ((withDensity_absolutelyContinuous _ _).map (readSite_continuous m i).measurable).trans
    (((observe_preserving m i).quasiMeasurePreserving.comp
      Measure.quasiMeasurePreserving_snd).absolutelyContinuous)

theorem charge_le_source (hm : 1 < m) (hδ : 0 < δ) (y : Cell m) :
    charge δ 0 y - 1 ≤ source δ 0 y := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact (sub_le_sub (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hm')
    (barrier_pos hδ 1 y).le)) le_rfl).trans (source_zero hδ y)

variable {f : Cell (m+1) → ℝ}

/-- In every transverse dimension at least two, the occupation measure
of a ball is at most a fixed constant times its squared radius. -/
theorem visit_ball (hm : 1 < m) (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : Proposition1Solution p ρ w e (field e g) f κ θ σ T)
    (hp : FiniteEntropyDensity (base N m) p) (hT : 0 ≤ T) (hσ : 0 < σ)
    (i : Fin N) (x : Cell m) (hr : r ∈ Ioc (0:ℝ) 1) :
    (visit ρ T i).real (closedBall x r) ≤
      (ballFactor m * occupationCost p σ T) * r^2 := by
  let c := -x - offset m
  haveI := particleLaw_finite (ν := torusVolume (m+1)) h.measurable h.nonneg h.mass
  haveI : IsFiniteMeasure (visit ρ T i) := by unfold visit; infer_instance
  have hr' : r^2 ∈ Ioc (0:ℝ) 1 := ⟨sq_pos_of_pos hr.1, pow_le_one₀ hr.1.le hr.2⟩
  have hj := charge_test m hr'.1 0
  have hh := log_budget hm he hk h hp hT hσ hr' hj (charge_le_source hm hr'.1) i c
  have ht : Integrable (fun y => charge (r^2) 0 (y + c)) (visit ρ T i) := by
    obtain ⟨C, hC⟩ := hj.bounded
    exact Integrable.of_bound (hj.shift c).1.continuous.aestronglyMeasurable C
      (ae_of_all _ fun _ => hC _)
  have hn := mul_nonneg (ballFactor_nonneg m) hr'.1.le
  have hb : (closedBall x r).indicator (fun _ => (1:ℝ)) ≤
      (fun y => (ballFactor m * r^2) * charge (r^2) 0 (y + c)) := by
    intro y
    by_cases hy : y ∈ closedBall x r
    · rw [indicator_of_mem hy]
      exact charge_ball (by omega) hr.1 hy
    · rw [indicator_of_notMem hy]
      exact mul_nonneg hn (charge_nonneg hr'.1 (le_refl 0) _)
  have hz := integral_mono ((integrable_const _).indicator measurableSet_closedBall)
    (ht.const_mul _) hb
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
    integral_const_mul] at hz
  exact hz.trans ((mul_le_mul_of_nonneg_left hh hn).trans_eq (mul_right_comm _ _ _))

end

end Shear

end JabinWang
