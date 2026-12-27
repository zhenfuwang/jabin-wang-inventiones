import JabinWang.TorusMeasure
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# A covering estimate for the large local averages in Lemma 5

A disjoint selection of balls separates the costs. Enlarging each
selected ball by four covers the entire level set in the unit cell.
The estimate uses outer measure and requires no regularity of the
level set or the assignment of radii.
-/

namespace JabinWang.Morrey
open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ} {F : Cell d → ℝ} {S : Set (Cell d)} {A : ℝ}

private theorem disjoint_cost {ι : Type*} [Countable ι] (s t : ι → Set (Cell d))
    (hs : ∀ i, MeasurableSet (s i)) (hp : Pairwise fun i j => Disjoint (s i) (s j))
    (hb : ∀ i, s i ⊆ closedBall 0 5) (hc : S ⊆ ⋃ i, t i)
    (hn : ∀ x, 0 ≤ F x) (hi : IntegrableOn F (closedBall 0 5) volume)
    (ha : 0 ≤ A) (h : ∀ i, volume (t i) ≤ ENNReal.ofReal (A * ∫ x in s i, F x)) :
    volume S ≤ ENNReal.ofReal (A * ∫ x in closedBall 0 5, F x) := by
  have hu := iUnion_subset hb
  have he := hasSum_integral_iUnion hs hp (hi.mono_set hu)
  have hv := he.mul_left A
  refine (measure_mono hc).trans ((measure_iUnion_le t).trans ((ENNReal.tsum_le_tsum h).trans ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg ha (integral_nonneg hn))
    hv.summable, hv.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ fun _ hx => hu hx)) ha)

theorem cover_estimate (hn : ∀ x, 0 ≤ F x) (hi : IntegrableOn F (closedBall 0 5) volume)
    (ha : 0 < A) (hb : ∀ x ∈ S, ∃ r : ℝ, r ∈ Ioc 0 1 ∧
      A * r ^ d ≤ ∫ y in closedBall x (4*r), F y) :
    (torusVolume d).real S ≤ 32^d / A * ∫ x in closedBall 0 5, F x := by
  let Q : Set (Cell d) := univ.pi fun _ => Ico 0 1
  let T := {z : Cell d × ℝ | z.1 ∈ S ∩ Q ∧ z.2 ∈ Ioc 0 1 ∧
    A * z.2 ^ d ≤ ∫ y in closedBall z.1 (4*z.2), F y}
  obtain ⟨u,hu,hd,hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall T
    Prod.fst (fun z => 4*z.2) 4 (fun z hz => by linarith [hz.2.1.2]) 4 (by norm_num)
  have hcount : u.Countable := hd.countable_of_nonempty_interior fun z hz => by
    have hr : 0 < 4 * z.2 := mul_pos (by norm_num) (hu hz).2.1.1
    exact ⟨z.1, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hr)⟩
  letI : Countable u := hcount.to_subtype
  let s := fun i : u => closedBall i.val.1 (4*i.val.2)
  let t := fun i : u => closedBall i.val.1 (4*(4*i.val.2))
  have hp : Pairwise fun i j => Disjoint (s i) (s j) := fun i j hij =>
    hd i.property j.property (fun he => hij (Subtype.ext he))
  have hsub (i : u) : s i ⊆ closedBall 0 5 := by
    have hq : i.val.1 ∈ Q := (hu i.property).1.2
    have hx : ‖i.val.1‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hq j trivial).1]
      exact (hq j trivial).2.le
    intro y hy
    refine mem_closedBall.mpr ((dist_triangle y i.val.1 0).trans ?_)
    rw [dist_zero_right]
    have hr := (hu i.property).2.1.2
    have he : dist y i.val.1 ≤ 4*i.val.2 := mem_closedBall.mp hy
    linarith
  have hcover : S ∩ Q ⊆ ⋃ i, t i := by
    intro x hx
    obtain ⟨r,hr,he⟩ := hb x hx.1
    obtain ⟨b,hb,hbe⟩ := hc (x,r) ⟨hx,hr,he⟩
    exact mem_iUnion.mpr ⟨⟨b,hb⟩, hbe (mem_closedBall_self
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hr.1.le))⟩
  have hv (i : u) : volume (t i) ≤ ENNReal.ofReal (32^d / A * ∫ x in s i, F x) := by
    have hr := (hu i.property).2.1.1
    have hl := (hu i.property).2.2
    unfold t
    rw [Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [show (2 : ℝ)*(4*(4*i.val.2)) = 32*i.val.2 by ring, mul_pow]
    exact le_of_eq (by field_simp)
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have he := disjoint_cost s t (fun _ => measurableSet_closedBall) hp hsub hcover hn hi
    (by positivity) hv
  rw [Measure.real, torusVolume, Measure.restrict_apply' hQ]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg hn)))

end JabinWang.Morrey
