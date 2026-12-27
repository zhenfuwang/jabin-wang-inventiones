import JabinWang.InviscidSlopeSlice
import JabinWang.MeasurablePartials

/-!
# Identifying the logarithmic gradient of a weak reference

First identify derivatives on the Euclidean cover, where mollification
gives uniqueness. Then transfer the product identity back to any periodic
version of the original density.
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ} {u v : Cell d → ℝ} {g s : Fin d → Cell d → ℝ} {c B C : ℝ}

theorem TorusW11.cover_partial (h : TorusW11 u g) (j) :
    WeakPartial volume u (g j) (Pi.single j 1) :=
  (h.weak j).weak_L1 h.periodic h.integrable (h.periodic_grad j) (h.integrable_grad j)

theorem TorusW11.congr_ae (h : TorusW11 u g) (he : u =ᵐ[volume] v)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic v (fun i => (b i : ℝ)))
    (hs : ∀ j, g j =ᵐ[volume] s j)
    (ht : ∀ j, ∀ b : Fin d → ℤ, Function.Periodic (s j) (fun i => (b i : ℝ))) :
    TorusW11 v s := by
  have hu : u =ᵐ[torusVolume d] v := ae_restrict_of_ae he
  have hg (j) : g j =ᵐ[torusVolume d] s j := ae_restrict_of_ae (hs j)
  refine ⟨hp, h.integrable.congr hu, ht, fun j => (h.integrable_grad j).congr (hg j), ?_⟩
  intro j ψ hψ
  exact (integral_congr_ae ((hg j).symm.mul (ae_eq_refl ψ))).trans
    ((h.weak j ψ hψ).trans (congrArg Neg.neg
      (integral_congr_ae (hu.mul (ae_eq_refl (cellPartial j ψ))))))

theorem WeakPartial.unique_ae {a b : Cell d → ℝ} {z : Cell d}
    (h : WeakPartial volume u a z) (h' : WeakPartial volume u b z)
    (hu : LocallyIntegrable u volume) (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) : a =ᵐ[volume] b :=
  (h.partialVersion_eq (F := fun _ => u) (s := 0) hu ha).symm.trans
    (h'.partialVersion_eq (F := fun _ => u) (s := 0) hu hb)

namespace Inviscid.RegularSlice

theorem score_ae (h : RegularSlice u g c C) (hc : 0 < c) (hb : ∀ x, u x ≤ B)
    (he : u =ᵐ[volume] v) (hs : TorusW11 (fun x => Real.log (v x)) s) (j) :
    s j =ᵐ[volume] fun x => g j x / u x := by
  have hh := (h.weak_cover j).log h.continuous (h.local_grad j) hc h.lower hb
  have hw := (hs.cover_partial j).congr (he.fun_comp Real.log) (ae_eq_refl _)
  exact hw.unique_ae hh (h.continuous.log (fun x => (hc.trans_le (h.lower x)).ne')).locallyIntegrable
    (hs.local_grad j) ((locallyIntegrable_const (C / c)).mono
      ((h.measurable j).div h.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => (quotient_bound hc (h.lower x) (h.bound j x)).trans (le_abs_self _)))

theorem score_product (h : RegularSlice u g c C) (hc : 0 < c) (hb : ∀ x, u x ≤ B)
    (he : u =ᵐ[volume] v) (hp : ∀ b : Fin d → ℤ, Function.Periodic v (fun i => (b i : ℝ)))
    (hs : TorusW11 (fun x => Real.log (v x)) s) :
    TorusW11 v (fun j x => v x * s j x) := by
  refine h.toTorusW11.congr_ae he hp ?_ ?_
  · intro j
    filter_upwards [he, h.score_ae hc hb he hs j] with x hx hj
    rw [hj, ← hx, mul_div_cancel₀ _ (hc.trans_le (h.lower x)).ne']
  · exact fun j b x => congrArg₂ (· * ·) (hp b x) (hs.periodic_grad j b x)

end Inviscid.RegularSlice
end JabinWang
