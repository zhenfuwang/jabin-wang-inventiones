import JabinWang.SkewInterfacePeak

/-!
# Smooth tests that detect both interfaces
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

namespace Skew

namespace Potential

variable {d m : ℕ} {a : ℝ}

def faceTest (j : Fin d) (a : ℝ) (n : ℕ) (x : Cell d) : ℝ :=
  peak (x j) ^ n - peak (x j - a) ^ n

theorem face_test (j : Fin d) (a : ℝ) (n : ℕ) : PeriodicTest (faceTest j a n) := by
  refine ⟨by unfold faceTest peak; fun_prop,fun b x => ?_⟩
  simp only [faceTest, peak, Pi.add_apply, add_sub_right_comm (x j) _ a, add_mul,
    Real.cos_add_int_mul_two_pi]

theorem face_bound (j : Fin d) (a : ℝ) (n : ℕ) (x : Cell d) :
    |faceTest j a n x| ≤ 1 := by
  have hb (r : ℝ) : peak r ^ n ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (peak_bounds r).1 n, pow_le_one₀ (peak_bounds r).1 (peak_bounds r).2⟩
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hb _).1).trans (hb _).2,
    (sub_le_self _ (hb _).1).trans (hb _).2⟩

theorem peak_neg (r : ℝ) : peak (-r) = peak r := by simp [peak]

theorem face_vanish (j : Fin d) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ x ∂torusVolume d, Tendsto (fun n => faceTest j a n x) atTop (𝓝 0) := by
  have ht : ∀ᵐ y ∂volume.restrict (Ico (0 : ℝ) 1), y ∈ Ioo (0 : ℝ) 1 ∧ y ≠ a := by
    rw [restrict_Ico_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    have hn : ∀ᵐ y : ℝ ∂volume, y ≠ a := by
      rw [ae_iff]
      simp
    exact (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hn)
  filter_upwards [(torus_projection j).quasiMeasurePreserving.ae ht] with x hx
  have hu : x j ∈ Ioo (0:ℝ) 1 ∧ x j ≠ a := hx
  have hi : Tendsto (fun n : ℕ => peak (x j - a) ^ n) atTop (𝓝 0) := by
    rcases hu.2.lt_or_gt with h | h
    · rw [show x j - a = -(a - x j) by ring,peak_neg]
      exact peak_decay ⟨sub_pos.mpr h,(sub_le_self _ hu.1.1.le).trans_lt ha.2⟩
    exact peak_decay ⟨sub_pos.mpr h,(sub_le_self _ ha.1.le).trans_lt hu.1.2⟩
  simpa only [faceTest,sub_zero] using (peak_decay hu.1).sub hi

theorem face_action {i j : Fin (m+1)} (hij : i ≠ j) (ha : a ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => potentialKernel (band i j a).coeff i (faceTest j a n)) atTop (𝓝 2) := by
  have he : peak 0 = 1 := by norm_num [peak]
  have ht := ((peak_decay ha).const_sub 1).sub ((peak_decay ha).sub_const 1)
  have hz : (1:ℝ) - 0 - (0 - 1) = 2 := by norm_num
  rw [hz] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [band_action hij ha _ (face_test j a n)]
  simp [faceTest, he, peak_neg]

end Potential

end Skew

end

end JabinWang
