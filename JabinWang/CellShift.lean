import JabinWang.TorusMeasure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Translation invariance on the half-open cell

The integer lattice has the unit cell as a fundamental domain. Integrating
a periodic lift over a translate gives the same integral, including for
functions that are only defined up to a null set on the torus.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ}

private def latticeMap (d : ℕ) : (Fin d → ℤ) →+ Cell d where
  toFun b j := b j
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

private theorem cell_domain (d : ℕ) :
    IsAddFundamentalDomain (latticeMap d).range
      (univ.pi fun _ : Fin d => Ico (0 : ℝ) 1) volume := by
  refine IsAddFundamentalDomain.mk'
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet fun x => ?_
  let z := fun j => -⌊x j⌋
  have ha (b : Fin d → ℤ) : (latticeMap d).rangeRestrict b +ᵥ x ∈
      univ.pi (fun _ : Fin d => Ico (0 : ℝ) 1) ↔ b = z := by
    change (∀ j ∈ (univ : Set (Fin d)), (b j : ℝ) + x j ∈ Ico (0 : ℝ) 1) ↔ _
    simp only [mem_univ, forall_const, ← Int.floor_eq_zero_iff, add_comm (_ : ℝ) (x _),
      Int.floor_add_intCast, funext_iff, z]
    exact forall_congr' fun j => by omega
  refine ⟨(latticeMap d).rangeRestrict z, (ha z).mpr rfl, ?_⟩
  intro a
  obtain ⟨b, rfl⟩ := (latticeMap d).rangeRestrict_surjective a
  exact fun h => congrArg _ ((ha b).mp h)

/-- Translation invariance for periodic integrands on the unit cell. -/
theorem integral_cell_shift {f : Cell d → ℝ}
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ))) (a : Cell d) :
    (∫ x, f (x + a) ∂torusVolume d) = ∫ x, f x ∂torusVolume d := by
  letI : Countable (latticeMap d).range :=
    Function.Surjective.countable (latticeMap d).rangeRestrict_surjective
  have h := cell_domain d
  have he : MeasurableEmbedding (a + ·) :=
    (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
  simp_rw [add_comm _ a]
  rw [torusVolume, ← (measurePreserving_add_left volume a).setIntegral_image_emb he f]
  apply (h.vadd_of_comm a).setIntegral_eq h
  intro g x
  obtain ⟨b, rfl⟩ := (latticeMap d).rangeRestrict_surjective g
  change f ((fun i => (b i : ℝ)) + x) = f x
  rw [add_comm, hp b x]

/-- The change of variables `x ↦ a - x` preserves the integral of any periodic lift. -/
theorem integral_cell_sub {f : Cell d → ℝ}
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ))) (a : Cell d) :
    (∫ x, f (a - x) ∂torusVolume d) = ∫ x, f x ∂torusVolume d := by
  letI : Countable (latticeMap d).range :=
    Function.Surjective.countable (latticeMap d).rangeRestrict_surjective
  have h := cell_domain d
  have he : MeasurableEmbedding (a - ·) :=
    (Homeomorph.subLeft a).isClosedEmbedding.measurableEmbedding
  have hr := Measure.measurePreserving_sub_left volume a
  let e := Function.Involutive.toPerm (a - ·) (sub_sub_cancel a)
  have hd := h.image_of_equiv e hr.quasiMeasurePreserving
    (Equiv.neg (latticeMap d).range) (by
      intro g x
      change a - (-(g : Cell d) + x) = (g : Cell d) + (a - x)
      abel)
  rw [torusVolume, ← hr.setIntegral_image_emb he f]
  apply hd.setIntegral_eq h
  intro g x
  obtain ⟨b, rfl⟩ := (latticeMap d).rangeRestrict_surjective g
  change f ((fun i => (b i : ℝ)) + x) = f x
  rw [add_comm, hp b x]

end JabinWang
