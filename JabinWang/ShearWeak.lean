import JabinWang.ShearTest

/-!
# A transverse heat identity for parallel distributional interactions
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

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ} {s : ℝ}

/-- The force from the other particles may be singular in the
longitudinal direction. Its transverse components vanish on tests. -/
def Parallel (κ : KernelDistribution (m+1)) : Prop :=
  ∀ j, j ≠ 0 → ∀ φ, PeriodicTest φ → κ j φ = 0

theorem parallel_zero (m : ℕ) : Parallel (0 : KernelDistribution (m+1)) :=
  fun _ _ _ _ => rfl

def probe (i : Fin N) (u : Cell m → ℝ) (η : ℝ → ℝ) (z : Slab N m) :=
  lift i u z.2 * η z.1

def heat (σ : ℝ) (u : Cell m → ℝ) (η : ℝ → ℝ) (t : ℝ) (y : Cell m) :=
  u y * deriv η t + σ * (lap u y * η t)

theorem regular (he : Orthonormal ℝ e) (g : Cell m → ℝ) (σ : ℝ)
    (hu : PeriodicTest u) (hη : ContDiff ℝ ∞ η) (i : Fin N) (z : Slab N m) :
    regularParticleTest e (field e g) σ (probe i u η) z = heat σ u η z.1 (observe i z.2) := by
  simp only [regularParticleTest,probe,heat]
  rw [deriv_const_mul _ (hη.differentiable (by simp) z.1),
    jointLaplacian_mul_const (lift_test hu i),lap_lift hu]
  have hz (k : Fin N) :
      ⟪field e g (z.2 k), (movingTest e (probe i u η)).grad k z⟫ = 0 := by
    simp only [probe,movingTest,configuration_grad_mul_const (lift_test hu i),
      real_inner_smul_right,field_lift he hu,mul_zero]
  simp only [hz,Finset.sum_const_zero,add_zero,lift,Function.comp_apply]

theorem Parallel.no_action (hk : Parallel κ) (he : Orthonormal ℝ e) (hu : PeriodicTest u)
    (i : Fin N) (μ : Measure (Slab N m)) (η : ℝ → ℝ) :
    particleInteraction μ κ e (probe i u η) = 0 := by
  unfold particleInteraction
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
  unfold particleAction
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr (fun n => ?_)
  simp only [pairRow]
  symm
  suffices h : (∑ l ∈ Finset.univ.erase k, ∫ z, ⟪(movingTest e (probe i u η)).grad k z, e j⟫ *
      regularizedAction κ j n (z.2 k - z.2 l) ∂μ) = 0 by rw [h,zero_div]
  refine Finset.sum_eq_zero fun l _ => integral_eq_zero_of_ae ?_
  refine ae_of_all _ fun z => ?_
  dsimp only [Pi.zero_apply]
  by_cases hj : j = 0
  · subst j
    have hd := field_lift (g := fun _ => 1) he hu i k z
    simp only [field,one_smul] at hd
    rw [real_inner_comm] at hd
    simp only [probe,movingTest,configuration_grad_mul_const (lift_test hu i),
      real_inner_smul_left,hd,mul_zero,zero_mul]
  · have hz (x : Cell (m+1)) : regularizedAction κ j n x = 0 := by
      refine hk j hj _ (periodized_smooth ?_ ?_)
      · exact (smallBump (Cell (m+1)) n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
      · exact ((smallBump (Cell (m+1)) n).hasCompactSupport_normed (μ := volume)).comp_homeomorph
          (Homeomorph.subLeft x)
    rw [hz,mul_zero]

theorem heat_zero (hη : EarlyTest s η) {t : ℝ} (ht : s < t) (y : Cell m) :
    heat σ u η t y = 0 := by
  have hz : t ∉ tsupport η := fun h => (not_lt_of_ge ht.le) (hη.before h)
  simp [heat,deriv,fderiv_of_notMem_tsupport ℝ hz,image_eq_zero_of_notMem_tsupport hz]

/-- The initial pairing is recovered using a test supported inside
any positive time prefix. The right hand side involves only the
transverse heat operator. -/
theorem weak_heat (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : CompactParticleEquation ρ e (field e g) κ σ T)
    (hs : s ≤ T) (hη : EarlyTest s η) (h₀ : η 0 = 1)
    (hu : PeriodicTest u) (i : Fin N) :
    (∫ x, ρ 0 x * u (observe i x) ∂base N m) =
      -(∫ z, heat σ u η z.1 (observe i z.2) ∂particleLaw (base N m) ρ s) := by
  have hp := lift_test hu i
  have ha : MovingConfiguration (fun z => lift i u z.2) :=
    ⟨hp.1.comp contDiff_snd,fun _ => hp.2.1⟩
  have hb : EarlyTest T η :=
    ⟨hη.smooth,hη.compact,hη.before.trans (Iio_subset_Iio hs)⟩
  have hx := (h (probe i u η) (ha.mul_time hb.smooth) (hb.product _)).2
  rw [hk.no_action he hu,add_zero] at hx
  simp only [regular he g σ hu hb.smooth] at hx
  rw [integral_particleLaw_extend hs (fun z hz => heat_zero hη hz _)]
  simpa only [probe,h₀,mul_one,lift,Function.comp_apply] using (eq_neg_of_add_eq_zero_right hx)

end

end Shear

end JabinWang
