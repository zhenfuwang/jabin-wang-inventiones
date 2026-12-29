import JabinWang.JFA.SignedConsistency

/-!
# Identification of the current and recovery of the Fisher score

No boundary condition is needed on the derivative tests. The random
velocity translations act before the position update, so the signed
identity holds even for tests meeting a periodic face.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ContDiff Topology

variable {Y ι V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] {d : ℕ}
    {e : OrthonormalBasis (Fin d) ℝ V} {X : Coordinates ι Y V}
    {m : Measure Y} {M τ T h : ℝ} {p : Y → ℝ} {hp : Density m p}
    {φ : Y → ℝ} {ψ : ℝ × Y → ℝ} {B : Boundary Y}
    {q : ℝ → Y → ℝ} {w : ι × Fin d → ℝ × Y → ℝ}
    {G : Weighting m} {L : ℝ} (A : Scheme X m e M τ)

theorem Scheme.signed_limit (hp : Density m p) (hτ : 0 < τ) (j : ι × Fin d)
    (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    TendstoUniformlyOn (fun n t =>
      projection m (fun y => fderiv ℝ φ y (axis X e j))
        (Function.uncurry (incoming A.rule hp n)) t +
      projection m φ (edge A.rule hp τ n j) t)
      (fun _ => 0) (refinement : Filter ℕ) univ := by
  obtain ⟨C,hC⟩ := signed_error hd hs hτ (Fintype.card ι * speed M τ d) (axis X e) j
  obtain ⟨D,_,hD⟩ := test_bound hd hs
  have hu : Tendsto (fun n => C * Real.sqrt (mesh n)) (refinement : Filter ℕ) (𝓝 0) := by
    simpa using root_mesh_limit.const_mul C
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with n hn
  intro t _
  rw [dist_comm,Real.dist_eq,sub_zero]
  let R := A.rule (mesh n)
  let k := cell (mesh n) t
  let r := amplitude τ (mesh n)
  let S := R.shifts hp k
  let u := R.pre hp k
  have hP : Density m u := R.pre_density hp k
  have hi (σ) : Integrable (fun y => u y * φ ((S σ).fwd y)) m :=
    weighted_top (f := φ ∘ (S σ).fwd) hP (hd.continuous.measurable.comp (S σ).mp.measurable)
      (C := D) (fun _ => by rw [← Real.norm_eq_abs]; exact hD _)
  change |(∫ y, u y * fderiv ℝ φ y (axis X e j) ∂m) +
    ∫ y, current S r u j y * φ y ∂m| < ε
  rw [current_integral S hP r j hd.continuous.measurable hi,← sub_eq_add_neg,abs_sub_comm]
  have hg := (hd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis X e j))
  refine lt_of_le_of_lt (weighted_sub hP ?_ hg.measurable
    (hP.integrable.mul_of_top_left (compact_top hg (hs.fderiv_apply ℝ _))) ?_) hn
  · exact (measurable_avg (f := fun σ y => coin σ j * φ ((S σ).fwd y))
      fun σ => measurable_const.mul (hd.continuous.measurable.comp (S σ).mp.measurable)).div_const _
  · refine ae_of_all _ fun y => ?_
    rw [abs_sub_comm]
    have he (σ) : (S σ).fwd y =
        y + jump (axis X e) (vector X (A.force u y)) (mesh n) r σ := by
      rw [← vector_jump e A.frame]
      exact A.shift _ _ hP σ y
    simp_rw [he]
    exact hC _ (mesh_pos n) y _ (jump_bound e A.frame hτ.le (mesh_pos n) (mesh_le n)
      (A.bounded u hP y))

variable [SigmaFinite m] [FiniteDimensional ℝ Y]

theorem Scheme.weak_current (s : SliceControl G A.rule hp L T)
    (hc : CurrentLimit A.rule hp q τ w T) (hl : LimitPath A.rule hp q T)
    (hτ : 0 < τ) (j : ι × Fin d) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), WeakPartial m (q t) (fun y => w j (t,y)) (axis X e j) := by
  have hu : WeakLimit (cylinder m T) (fun n => Function.uncurry (incoming A.rule hp n))
      (Function.uncurry q) :=
    ⟨fun n => (before_path A.rule hp T n).integrable,hl.path.integrable,hl.cylinder_left s⟩
  have hv : WeakLimit (cylinder m T) (fun n => edge A.rule hp τ n j) (w j) :=
    ⟨fun n => (A.rule (mesh n)).integrable_currents hp (mesh_pos n) τ T j,hc.finite j,hc.weak j⟩
  apply simultaneous_partial (w := fun t y => w j (t,y))
    (hu.finite.prod_right_ae.and hv.finite.prod_right_ae)
  intro φ hd hs
  have hg := (hd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis X e j))
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hd.continuous
  obtain ⟨D,hD⟩ := (hs.fderiv_apply ℝ _).exists_bound_of_continuous hg
  exact (hu.project hg.measurable (C := D) (fun _ => by rw [← Real.norm_eq_abs]; exact hD _)).eq_neg
    (hv.project hd.continuous.measurable (C := C) fun _ => by rw [← Real.norm_eq_abs]; exact hC _)
    (A.signed_limit hp hτ j hd hs)

theorem Scheme.flux_score [BorelSpace V] [FiniteDimensional ℝ V]
    (s : SliceControl G A.rule hp L T) (hc : CurrentLimit A.rule hp q τ w T)
    (hl : LimitPath A.rule hp q T) : FluxScore X m q (score e q w) τ T :=
  current_score_derivative e A.frame hc hl (A.weak_current s hc hl)


end
end JabinWang.JFA.Split
