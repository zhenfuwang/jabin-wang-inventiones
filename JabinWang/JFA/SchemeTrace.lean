import JabinWang.JFA.SchemeRates
import JabinWang.JFA.GridError

/-!
# Equicontinuity estimates for the approximating probability traces
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ContDiff Topology

variable {Y ι V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {d : ℕ}
    {e : OrthonormalBasis (Fin d) ℝ V} {X : Coordinates ι Y V}
    {m : Measure Y} {M τ T h : ℝ} {p : Y → ℝ} {hp : Density m p}
    {φ : Y → ℝ} {ψ : ℝ × Y → ℝ} {B : Boundary Y}
    {q : ℝ → Y → ℝ} {w : ι × Fin d → ℝ × Y → ℝ}
    {G : Weighting m} {L : ℝ} (A : Scheme X m e M τ)
open Metric

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem Static.cutoff (h : Static B φ) (hT : 0 ≤ T) :
    ∃ ψ : ℝ × Y → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ B.Glued ψ ∧
      ∀ t ∈ Icc 0 T, ∀ y, ψ (t,y) = φ y := by
  let χ := bump ℝ (show 0 < T + 1 by positivity)
  refine ⟨fun z => χ z.1 * φ z.2,(χ.contDiff.comp contDiff_fst).mul
    (h.smooth.comp contDiff_snd),?_,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (χ.hasCompactSupport.isCompact.prod h.compact.isCompact)
    intro w hw
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hw),subset_tsupport _ (right_ne_zero_of_mul hw)⟩
  · intro x y hr t
    filter_upwards [h.glued x y hr t] with z hz
    exact congrArg₂ (· * ·) (congrArg χ (add_zero z.1)) hz
  · intro t ht y
    have hh : t ∈ closedBall (0:ℝ) χ.rIn := by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans (le_add_of_nonneg_right zero_le_one)
    change χ t * φ y = φ y
    rw [χ.one_of_mem_closedBall hh,one_mul]

theorem step_bound {a b g C D : ℝ} (hh : 0 < h) (hl : h ≤ 1)
    (hC : 0 ≤ C) (hg : |g| ≤ D) (he : |a-b-h*g| ≤ C*h*Real.sqrt h) :
    |a-b| ≤ (C+D)*h := by
  calc
    _ = |a-b-h*g+h*g| := by rw [sub_add_cancel]
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos hh,add_mul,mul_comm h |g|]
      exact add_le_add (he.trans (mul_le_of_le_one_right (by positivity)
        (Real.sqrt_le_one.mpr hl))) (mul_le_mul_of_nonneg_right hg hh.le)

theorem Scheme.trace (hp : Density m p) (u : Streaming X B A.rule)
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) : TraceEstimates B A.rule hp T := by
  constructor
  · intro φ hφ
    obtain ⟨ψ,hd,hs,hg,he⟩ := hφ.cutoff hT
    obtain ⟨C,hC,h⟩ := A.increment_error hp u hτ hd hs hg
    obtain ⟨D,hD,hb⟩ := A.rate_bound hp hd hs
    refine ⟨C+D,fun n s hs t ht => ?_⟩
    have hv (r) (hr : r ∈ Icc 0 T) :
        observe m (incoming A.rule hp n r) φ =
          A.value hp ψ (mesh n) (cell (mesh n) r) := by
      have hn := he (node (mesh n) (cell (mesh n) r))
        ⟨node_nonneg (mesh_pos n) _,((in_cell (mesh_pos n) hr.1).1.trans hr.2)⟩
      simp only [value,hn]
      rfl
    rw [hv s hs,hv t ht]
    refine cell_increment (mesh_pos n) (add_nonneg hC hD) (fun k => ?_) hs.1 ht.1
    exact step_bound (mesh_pos n) (mesh_le n) hC (hb _ k (node (mesh n) k))
      (h _ (mesh_pos n) (mesh_le n) k _ (by rw [sub_self,abs_zero]; exact (mesh_pos n).le))
  · intro φ hφ
    obtain ⟨ψ,hd,hs,_,he⟩ := hφ.cutoff hT
    obtain ⟨C,hC,h⟩ := A.velocity_step hτ hd hs
    obtain ⟨D,hD,hb⟩ := collision_rate A.frame e M τ hd hs
    refine ⟨C+D,fun n t ht => ?_⟩
    have hi := (A.rule (mesh n)).before_density hp (mesh n) t
    have hd' : |A.velocityRate ψ (incoming A.rule hp n t) t| ≤ D :=
      observe_bound hi fun y => (hb _ (A.bounded _ hi y)).bound (t,y)
    have herr := h _ (mesh_pos n) (mesh_le n) t t (by simp; exact (mesh_pos n).le) _ hi
    simp only [he t ht] at herr
    rw [dist_comm,Real.dist_eq]
    exact (step_bound (mesh_pos n) (mesh_le n) hC hd' herr).trans
      (mul_le_mul_of_nonneg_left (small_step (mesh_pos n) (mesh_le n)) (add_nonneg hC hD))


end
end JabinWang.JFA.Split
