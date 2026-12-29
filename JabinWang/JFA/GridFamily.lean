import JabinWang.JFA.PolynomialBase

/-!
# A family of time grids with a common refinement filter

The filter is fixed before choosing any test function or terminal
time. Consequently all limits below can be compared on overlaps.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology

def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_le (n : ℕ) : mesh n ≤ 1 := by
  unfold mesh
  rw [div_le_iff₀ (by positivity)]
  simp

theorem mesh_zero : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def refinement : Ultrafilter ℕ := Ultrafilter.of atTop

theorem refinement_le : (refinement : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

theorem mesh_limit : Tendsto mesh (refinement : Filter ℕ) (𝓝 0) := mesh_zero.mono_left refinement_le

variable {J Y : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Y]
  {m : Measure Y} {p : Y → ℝ} {τ B E T : ℝ}

def incoming (R : ℝ → Rule m J) (hp : Density m p) (n : ℕ) :=
  (R (mesh n)).before hp (mesh n)

def outgoing (R : ℝ → Rule m J) (hp : Density m p) (n : ℕ) :=
  (R (mesh n)).after hp (mesh n)

def edge (R : ℝ → Rule m J) (hp : Density m p) (τ : ℝ) (n : ℕ) :=
  (R (mesh n)).currents hp τ (mesh n)

def edgeCost (R : ℝ → Rule m J) (hp : Density m p) (τ : ℝ) (n : ℕ) :=
  (R (mesh n)).production hp τ (mesh n)

structure SliceControl (G : Weighting m) (R : ℝ → Rule m J) (hp : Density m p)
    (B T : ℝ) : Prop where
  normalized : Density m G.g
  finite : Integrable (boltz p) m
  left : ∀ n t, t ∈ Icc 0 T → Slice G (incoming R hp n t) (H m p) B
  right : ∀ n t, t ∈ Icc 0 T → Slice G (outgoing R hp n t) (H m p) B

namespace SliceControl

variable {G : Weighting m} {R : ℝ → Rule m J} {hp : Density m p}
    (s : SliceControl G R hp B T)
include s

theorem restrict {t : ℝ} (ht : t ≤ T) : SliceControl G R hp B t :=
  ⟨s.normalized,s.finite,fun n u hu => s.left n u (Icc_subset_Icc_right ht hu),
    fun n u hu => s.right n u (Icc_subset_Icc_right ht hu)⟩

theorem production_bound [SigmaFinite m] (hτ : 0 ≤ τ) (hT : 0 ≤ T) (n : ℕ) :
    τ * (∫ w, edgeCost R hp τ n w ∂cylinder m T) ≤ H m p + (1+B) := by
  have he := (R (mesh n)).prefix_entropy hp s.finite (mesh_pos n) hτ hT
  have hl := (s.right n T (right_mem_Icc.mpr hT)).lower s.normalized
  unfold outgoing at hl
  unfold edgeCost
  linarith only [he,hl]

theorem limit_left {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ q, Slice G q (H m p) B ∧
      Weak m refinement (fun n => incoming R hp n t) q ∧
      Lower refinement (fun n => H m (incoming R hp n t)) (H m q) :=
  slice_compact s.normalized (fun n => s.left n t ht)

end SliceControl

end
end JabinWang.JFA.Split
