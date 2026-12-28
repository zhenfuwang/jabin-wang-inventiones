import JabinWang.ShiftedFlux

/-!
# The spatial identity with the full entropy production
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s : ℝ}

namespace ShiftTrial

variable (D : ShiftTrial N d T)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (L : System d E) {K : ℝ}

def surcharge (z : SpaceTime N d) :=
  D.M.pressure (D.density z) * (L.production N T).f z +
    D.M.curvature (D.density z) * ∑ k, D.excess L k z

theorem spatial_identity (z : SpaceTime N d) :
    (∑ i, ∑ a, L.flux i a (dx i a D.u.val) D.witness.toState z) +
      (L.production N T).value D.witness.toState z * D.A z.1 +
      D.B z.1 * D.surcharge L z =
    L.remainder (fun x => D.potential (z.1,x)) z.2 := by
  have hf : (L.production N T).f z = ∑ i : Fin N, L.f (z.2 i) := rfl
  have he (i : Fin N) (a : Fin d) := D.flux_cancel L i a z
  rw [L.remainder_eq D.potential z,L.production_eq,surcharge,hf]
  simp_rw [← he]
  simp only [potential,show D.witness.p z = D.density z by rfl,Fintype.sum_prod_type,
    Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,add_mul,mul_add]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  ring_nf

def scoreCost (z : SpaceTime N d) :=
  D.density z ^ 2 + ∑ k, D.witness.w k z ^ 2

def shiftedCost (z : SpaceTime N d) := D.M.curvature (D.density z) * D.scoreCost z

theorem local_bound (hK : (L.production N T).Envelope K) (he : D.rate = shiftRate K) :
    ∀ᵐ z ∂region N d T,
      L.generator D.u.val D.witness.toState z +
        (D.witness.H z * D.h.a z.1 +
          (L.production N T).value D.witness.toState z * D.h.tail z.1) +
        shiftFactor K T L.σ * D.shiftedCost z ≤
      D.temporal z + L.remainder (fun x => D.potential (z.1,x)) z.2 := by
  filter_upwards [slab_time (base N d) T,hK.2] with z hz h
  have hb := D.M.discount (D.positive z) L.positive (fun j => D.witness.w j z)
    (fun j => (L.production N T).U j z) h hz.2
  have hr : shiftFactor K T L.σ * D.shiftedCost z ≤ D.B z.1 *
      (D.rate * D.M.cost (D.density z) + D.surcharge L z) := by
    rw [B,he,surcharge,← add_assoc]
    exact hb
  rw [← D.spatial_identity L z,← D.A_eq hz,System.generator,temporal,
    show D.witness.H z = entropy (D.density z) by rfl,show D.witness.p z = D.density z by rfl]
  linarith only [hr]

end ShiftTrial

end

end Existence

end JabinWang
