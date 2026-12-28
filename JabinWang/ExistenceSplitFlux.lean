import JabinWang.ExistenceFlux
import JabinWang.ExistenceRelative

/-!
# Splitting a weak flux into a regular term and a distributional action
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  {v : Population N d T} {b : SpaceTime N d → ℝ}

noncomputable def regular (i : Fin N) (a : Fin d) (b : SpaceTime N d → ℝ) (z : SpaceTime N d) :=
  b z * L.outside i a z + dx i a b z * L.σ

noncomputable def singular (i : Fin N) (a : Fin d) (b : SpaceTime N d → ℝ)
    (v : Population N d T) (z : SpaceTime N d) :=
  v.p z * (b z * particleRow (L.U a) i z) -
    ∑ j, pairing i j b v z * particleRow (L.W a j) i z

theorem regular_integrable (hv : v.FiniteCost) (hg : Gradient v) (i : Fin N) (a : Fin d)
    (hb : MovingConfiguration b) :
    Integrable (fun z => v.p z * L.regular i a b z) (region N d T) := by
  have hi := site_weighted hv hg le_rfl (L.force_measurable a)
    (L.divergence.component_periodic a) (L.multiplier a) i hb
  have hj := v.mass.mul_of_top_left ((moving_top T (dx_moving hb i a)).mul_const L.σ)
  simp only [regular,mul_add]
  exact hi.add hj

theorem singular_integral (hv : v.FiniteCost) (hg : Gradient v)
    (i : Fin N) (a : Fin d) (hb : MovingConfiguration b) :
    Integrable (L.singular i a b v) (region N d T) ∧
      (∫ z, L.singular i a b v z ∂region N d T) = particleAction (law v T) L.κ a i b := by
  have hi : Integrable (fun z => v.p z * (b z * particleRow (L.U a) i z)) (region N d T) :=
    v.mass.mul_of_top_left (bounded_product (moving_top T hb) (L.vector_top i a T))
  have hj (j) (_ : j ∈ Finset.univ) :
      Integrable (fun z => pairing i j b v z * particleRow (L.W a j) i z) (region N d T) :=
    ((pairing_integrand T i j hb).integrable v).mul_of_top_left (L.matrix_top i a j T)
  refine ⟨hi.sub (integrable_finset_sum _ hj), ?_⟩
  unfold singular
  rw [integral_sub hi (integrable_finset_sum _ hj), integral_finset_sum _ hj,
    particle_action hv hg le_rfl L.split i a hb]

theorem flux_integral (hv : v.FiniteCost) (hg : Gradient v)
    (i : Fin N) (a : Fin d) (hb : MovingConfiguration b) :
    (∫ z, L.flux i a b v z ∂region N d T) =
      (∫ z, v.p z * L.regular i a b z ∂region N d T) + particleAction (law v T) L.κ a i b := by
  obtain ⟨hs,he⟩ := L.singular_integral hv hg i a hb
  have hk : Integrable (fun z => pairing i a b v z * L.σ) (region N d T) :=
    ((pairing_integrand T i a hb).integrable v).mul_const _
  have hz : (∫ z, pairing i a b v z * L.σ ∂region N d T) = 0 := by
    rw [integral_mul_const, hg i a b hb, zero_mul]
  have hi := site_weighted hv hg le_rfl (L.force_measurable a)
    (L.divergence.component_periodic a) (L.multiplier a) i hb
  have hf := siteFlux_integral (L.multiplier a) (L.force_measurable a)
    (L.divergence.component_periodic a) hv hg i hb
  have ht := (siteFlux_integrand (L.multiplier a) i hb T).integrable v
  rw [← he, ← integral_add (L.regular_integrable hv hg i a hb) hs]
  refine (sub_eq_zero.mp ?_)
  have hl : Integrable (fun z => v.p z * L.regular i a b z + L.singular i a b v z)
      (region N d T) := (L.regular_integrable hv hg i a hb).add hs
  rw [← integral_sub ((L.flux_integrand i a hb T).integrable v) hl]
  have hzero : (∫ z, siteFlux (L.multiplier a) i b v z -
      (v.p z * (b z * fieldComponent L.F L.e a (z.2 i))) -
      pairing i a b v z * L.σ ∂region N d T) = 0 := by
    erw [integral_sub (ht.sub hi) hk,integral_sub ht hi,hf,hz,sub_self,sub_zero]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) hzero
  simp only [flux,regular,singular,outside,fieldComponent,pairing]
  ring

end System

end JabinWang.Existence
