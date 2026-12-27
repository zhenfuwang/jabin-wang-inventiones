import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous approximation of a cone of inequalities

A finite separation argument reduces all the constraints to one
positive linear combination. The test cone need not contain the zero
test. This allows a strictly positive terminal weight in the entropy
argument.
-/

namespace JabinWang.Existence
open Set Filter Finset
open scoped Topology

variable {X Y : Type*}

/-- The trial class is closed under mixing, with convex residuals.
The tests admit addition and strictly positive scaling. -/
structure Separation (C : X → Y → ℝ) : Prop where
  mix : ∀ x z a b, 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∃ w, ∀ y, C w y ≤ a * C x y + b * C z y
  add : ∀ y z, ∃ w, ∀ x, C x w = C x y + C x z
  scale : ∀ y a, 0 < a → ∃ w, ∀ x, C x w = a * C x y
  single : ∀ y, ∃ x, C x y ≤ 0

namespace Separation
variable {C : X → Y → ℝ}

theorem positive_sum (h : Separation C) {ι : Type*} (s : Finset ι)
    (y : ι → Y) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∀ x, ∑ i ∈ s, a i * C x (y i) = 0) ∨
      ∃ w, ∀ x, C x w = ∑ i ∈ s, a i * C x (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rcases (ha i).eq_or_lt with hz | hp
    · simpa only [← hz, zero_mul, zero_add] using ih
    obtain ⟨w, hw⟩ := h.scale (y i) (a i) hp
    right
    rcases ih with he | ⟨v, hv⟩
    · exact ⟨w, fun x => by rw [he x, add_zero, hw]⟩
    obtain ⟨u, hu⟩ := h.add w v
    exact ⟨u, fun x => by rw [hu, hw, hv]⟩

theorem finite [Nonempty X] (h : Separation C) {ι : Type*} [Fintype ι] (y : ι → Y) :
    ∃ x, ∀ i, C x (y i) < 1 := by
  classical
  let R (x : X) := fun i => C x (y i)
  let S := {f : ι → ℝ | ∃ x, ∀ i, R x i < f i}
  have ho : IsOpen S := by
    have he : S = ⋃ x, ⋂ i, {f : ι → ℝ | R x i < f i} := by
      ext f
      simp only [S, mem_setOf_eq, mem_iUnion, mem_iInter]
    rw [he]
    exact isOpen_iUnion fun x => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)
  have hc : Convex ℝ S := by
    rintro f ⟨x,hx⟩ g ⟨z,hz⟩ a b ha hb hab
    obtain ⟨w, hw⟩ := h.mix x z a b ha hb hab
    refine ⟨w, fun i => (hw (y i)).trans_lt ?_⟩
    change a * R x i + b * R z i < a * f i + b * g i
    rcases ha.eq_or_lt with h0 | hp
    · have hb' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx i).le ha)
        (mul_lt_mul_of_pos_left (hz i) hb')
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) hp)
      (mul_le_mul_of_nonneg_left (hz i).le hb)
  change (1 : ι → ℝ) ∈ S
  by_contra hnot
  obtain ⟨F, hF⟩ := geometric_hahn_banach_point_open hc ho hnot
  have hpos (x : X) : 0 < F (R x) := by
    have hf := hF (R x + 1) ⟨x, fun i => lt_add_one _⟩
    rw [map_add] at hf
    linarith
  let e : ι → ι → ℝ := fun i => Pi.single i 1
  let a := fun i => F (e i)
  have ha (i) : 0 ≤ a i := by
    by_contra! hn
    let x : X := Classical.arbitrary X
    let t := F (R x) / (-a i)
    have ht : 0 ≤ t := div_nonneg (hpos x).le (neg_nonneg.mpr hn.le)
    have hf := hF (R x + 1 + t • e i) ⟨x, fun j => ?_⟩
    · rw [map_add, map_add, map_smul, smul_eq_mul] at hf
      have he : t * a i = -F (R x) := by
        unfold t
        rw [div_neg, neg_mul, div_mul_cancel₀ _ hn.ne]
      change F 1 < F (R x) + F 1 + t * a i at hf
      linarith
    · exact (lt_add_one _).trans_le (le_add_of_nonneg_right
        (mul_nonneg ht (show 0 ≤ e i j from by simp [e, Pi.single_apply]; split <;> simp)))
  have he (x : X) : F (R x) = ∑ i, a i * C x (y i) := by
    have hr : R x = ∑ i, R x i • e i := by
      ext i
      simp [e, sum_apply, Pi.single_apply]
    rw [hr, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rcases h.positive_sum univ y a ha with hz | ⟨w, hw⟩
  · let x : X := Classical.arbitrary X
    exact (hpos x).ne' ((he x).trans (hz x))
  obtain ⟨x,hx⟩ := h.single w
  exact (hpos x).not_ge (((he x).trans (hw x).symm).trans_le hx)

/-- One filter makes every test residual eventually smaller than
any prescribed positive tolerance. -/
theorem simultaneous [Nonempty X] (h : Separation C) :
    ∃ U : Ultrafilter X, ∀ y ε, 0 < ε → ∀ᶠ x in (U : Filter X), C x y ≤ ε := by
  classical
  choose p hp using fun s : Finset Y => h.finite (fun i : s => (i : Y))
  let L := Ultrafilter.of (atTop : Filter (Finset Y))
  refine ⟨L.map p, fun y ε hε => ?_⟩
  obtain ⟨z, hz⟩ := h.scale y ε⁻¹ (inv_pos.mpr hε)
  change ∀ᶠ s in (L : Filter (Finset Y)), C (p s) y ≤ ε
  filter_upwards [(eventually_ge_atTop ({z} : Finset Y)).filter_mono
    (Ultrafilter.of_le atTop)] with s hs
  have hi := hp s ⟨z, hs (mem_singleton_self z)⟩
  change C (p s) z < 1 at hi
  rw [hz, inv_mul_lt_iff₀ hε, mul_one] at hi
  exact hi.le

end Separation
end JabinWang.Existence
