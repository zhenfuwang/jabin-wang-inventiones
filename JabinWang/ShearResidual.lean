import JabinWang.ShearAdvection

/-!
# Separating the bounded weak residual from the external current
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff
open Existence (System Population Initial Test PopulationLimit law region
  dx dx_moving truncate truncate_measurable truncate_integrable truncate_top
  moving_top density_initial density_law)

noncomputable section

variable {m N : ℕ} {T σ θ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}
  {κ : KernelDistribution (m+1)}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}

variable {P : Initial N (m+1)} {v : Population N (m+1) T}
  {φ : Slab N m → ℝ} {q : ℕ → Population N (m+1) T} {L : Ultrafilter ℕ}

namespace Truncations

variable (A : Truncations e g κ σ)

include A in
theorem regular_zero (hv : v.FiniteCost) (hg : Existence.Gradient v)
    (hφ : MovingConfiguration φ) :
    Integrable (regularParticleTest e 0 σ φ) (law v T) := by
  have hi := ((A.system 0).regular_law hv hg hφ).1
  rw [A.zero_field] at hi
  exact hi

theorem residual_zero (P : Initial N (m+1)) (hv : v.FiniteCost)
    (hg : Existence.Gradient v) (u : Test N (m+1) T) :
    (A.system 0).residual P u v =
      (∫ x, P.p x * u.val (0,x) ∂base N m) +
        ((∫ z, regularParticleTest e 0 σ u.val z ∂law v T) +
          particleInteraction (law v T) κ e u.val) := by
  rw [System.residual,(A.system 0).generator_integral hv hg u.moving,A.zero_field]
  rfl

theorem residual_split (P : Initial N (m+1)) (hv : v.FiniteCost)
    (hg : Existence.Gradient v) (n : ℕ) (u : Test N (m+1) T)
    (hi : Integrable (advection (truncate g n) u.val) (law v T)) :
    (A.system n).residual P u v = (A.system 0).residual P u v +
      ∫ z, advection (truncate g n) u.val z ∂law v T := by
  rw [A.residual_zero P hv hg u,System.residual,(A.system n).generator_integral hv hg u.moving]
  change (∫ x, P.p x * u.val (0,x) ∂base N m) +
    ((∫ z, regularParticleTest e (field e (truncate g n)) σ u.val z ∂law v T) +
      particleInteraction (law v T) κ e u.val) = _
  simp_rw [regular_decomposition A.orthonormal]
  rw [integral_add (A.regular_zero hv hg u.moving) hi]
  ring

theorem residual_limit (hl : PopulationLimit L q v) (hL : (L : Filter ℕ) ≤ atTop)
    (he : ∀ n, (A.system n).Evolution P T (q n))
    (hi : Admissible P.p g σ T)
    (hq : ∀ n i, (law (q n) T).map (readSite i) = heatMeasure (site i P.p) σ T)
    (u : Test N (m+1) T) :
    (A.system 0).residual P u v + (∫ z, advection g u.val z ∂law v T) = 0 := by
  have ht := hl _ ((A.system 0).residual_observable P u)
  have hc := advection_limit hl hL u.moving A.speed.measurable hi hq
  refine tendsto_nhds_unique_of_eventuallyEq (ht.add hc) tendsto_const_nhds
    (Eventually.of_forall fun n => ?_)
  have hm := A.speed.measurable
  have ha := (advection_integral u.moving (truncate_measurable hm n)
    (hi.cut hm n) (hq n)).1
  exact (A.residual_split P (he n).finite (he n).gradient n u ha).symm.trans ((he n).equation u)

end Truncations

end

end Shear

end JabinWang
