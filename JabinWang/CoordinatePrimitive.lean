import JabinWang.CirclePrimitive
import JabinWang.AbsolutePotential

/-!
# Integrable profiles in any coordinate of the torus

The centered profile is the derivative of a bounded periodic field in
its own coordinate. Every transverse weak derivative vanishes. Applying
the construction to the absolute value gives the particle integrability
criterion for one-coordinate profiles.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {n d : ℕ} {u : ℝ → ℝ}

theorem torus_projection (j : Fin d) :
    MeasurePreserving (fun x : Cell d => x j) (torusVolume d) (volume.restrict (Ico 0 1)) := by
  letI : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  rw [torusVolume, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_eval (fun _ : Fin d => volume.restrict (Ico (0 : ℝ) 1)) j

theorem integrable_coordinate (hi : Integrable u (volume.restrict (Ico 0 1))) (j : Fin d) :
    Integrable (fun x : Cell d => u (x j)) (torusVolume d) :=
  (torus_projection j).integrable_comp_of_integrable hi

theorem torus_integral_coord {f : Cell (n + 1) → ℝ}
    (hf : Integrable f (torusVolume (n + 1))) (j : Fin (n + 1)) :
    (∫ x, f x ∂torusVolume (n + 1)) =
      ∫ y, (∫ a in Ico (0 : ℝ) 1, f (j.insertNth (α := fun _ => ℝ) a y)) ∂torusVolume n := by
  let m := volume.restrict (Ico (0 : ℝ) 1)
  have he (d : ℕ) : torusVolume d = Measure.pi (fun _ : Fin d => m) :=
    Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Ico 0 1)
  rw [he] at hf
  rw [he, he]
  have h := (measurePreserving_piFinSuccAbove (fun _ => m) j).symm
  rw [← h.integral_comp']
  exact integral_prod_symm _ (h.integrable_comp_of_integrable hf)

theorem PeriodicTest.coord_line {φ : Cell (n + 1) → ℝ} (hφ : PeriodicTest φ)
    (j : Fin (n + 1)) (y : Cell n) :
    let X := fun a => j.insertNth (α := fun _ => ℝ) a y
    (∀ a, HasDerivAt (fun t : ℝ => φ (X t)) (cellPartial j φ (X a)) a) ∧
      Continuous (fun t => cellPartial j φ (X t)) ∧ φ (X 0) = φ (X 1) := by
  let v : Cell (n + 1) := Pi.single j 1
  let z := j.insertNth (α := fun _ => ℝ) 0 y
  let X := fun a => j.insertNth (α := fun _ => ℝ) a y
  have he (a : ℝ) : X a = z + a • v := by
    ext i
    by_cases hi : i = j
    · simp [hi, X, z, v]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [X, z, v, Fin.succAbove_ne]
  change (∀ a, HasDerivAt (fun t : ℝ => φ (X t)) (cellPartial j φ (X a)) a) ∧
      Continuous (fun t => cellPartial j φ (X t)) ∧ φ (X 0) = φ (X 1)
  simp_rw [he]
  refine ⟨fun a => ?_, (hφ.partial j).1.continuous.comp (by fun_prop), ?_⟩
  · have hv : HasDerivAt (fun t : ℝ => z + t • v) v a := by
      simpa only [one_smul] using ((hasDerivAt_id' a).smul_const v).const_add z
    exact (hφ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a hv
  · have hv : v = fun i => (((Pi.single j 1 : Fin (n + 1) → ℤ) i) : ℝ) := by
      ext i
      simp [v, Pi.single_apply, apply_ite]
    rw [zero_smul, add_zero, one_smul, hv, hφ.2 _ z]

/-- The one-dimensional primitive supplies a bounded potential on each
coordinate circle. -/
theorem coordinate_parts (hi : Integrable u (volume.restrict (Ico 0 1)))
    (j : Fin d) {φ : Cell d → ℝ} (hφ : PeriodicTest φ) :
    (∫ x, circleCentered u (x j) * φ x ∂torusVolume d) =
      -(∫ x, circlePrimitive u (x j) * cellPartial j φ x ∂torusVolume d) := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    obtain ⟨hm, B, hb⟩ := circlePrimitive_bounded hi
    have hc := integrable_coordinate (circleCentered_integrable hi) j
    have hp : Integrable (fun x : Cell (n + 1) => circlePrimitive u (x j)) (torusVolume _) :=
      Integrable.of_bound (hm.comp (measurable_pi_apply j)).aestronglyMeasurable B
        (ae_of_all _ fun _ => hb _)
    rw [torus_integral_coord (hφ.integrable_mul_right hc) j,
      torus_integral_coord ((hφ.partial j).integrable_mul_right hp) j, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    obtain ⟨hd, hg, _⟩ := hφ.coord_line j y
    simpa only [Fin.insertNth_apply_same] using circlePrimitive_parts hi hd hg

/-- A transverse derivative of a one-coordinate L¹ profile is zero. -/
theorem coordinate_transverse (hi : Integrable u (volume.restrict (Ico 0 1)))
    {i j : Fin d} (hij : i ≠ j) {φ : Cell d → ℝ} (hφ : PeriodicTest φ) :
    (∫ x, u (x i) * cellPartial j φ x ∂torusVolume d) = 0 := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    have hc := integrable_coordinate hi i
    rw [torus_integral_coord ((hφ.partial j).integrable_mul_right hc) j]
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (integral_zero _ _)
    obtain ⟨hd, hg, he⟩ := hφ.coord_line j y
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij
    simp only [Fin.insertNth_apply_succAbove, integral_const_mul, restrict_Ico_eq_restrict_Ioc]
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (hg.intervalIntegrable _ _), he, sub_self, mul_zero]

theorem coordinate_absolutePotential (hi : Integrable u (volume.restrict (Ico 0 1)))
    (j : Fin d) : AbsolutePotential (fun x : Cell d => u (x j)) := by
  let g := fun y => |u y|
  let V := fun (i : Fin d) (x : Cell d) => if i = j then circlePrimitive g (x j) else 0
  have hg : Integrable g (volume.restrict (Ico 0 1)) := hi.abs
  obtain ⟨hm, B, hb⟩ := circlePrimitive_bounded hg
  have hV (i) : MemLp (V i) ∞ (torusVolume d) := by
    by_cases h : i = j
    · simp only [V, if_pos h]
      exact memLp_top_of_bound (hm.comp (measurable_pi_apply j)).aestronglyMeasurable B
        (ae_of_all _ fun _ => hb _)
    · simp only [V, if_neg h]
      exact memLp_const _
  refine ⟨circleMean g, V, hV, fun φ hφ => ?_⟩
  have hl := coordinate_parts hg j hφ
  have hgi := integrable_coordinate hg j
  simp only [circleCentered, sub_mul] at hl
  rw [integral_sub (hφ.integrable_mul_right hgi) (hφ.integrable.const_mul _),
    integral_const_mul, sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg] at hl
  rw [Finset.sum_eq_single j]
  · simpa only [V, if_pos rfl] using hl
  · intro i _ hij
    simp [V, hij]
  · simp

end JabinWang
