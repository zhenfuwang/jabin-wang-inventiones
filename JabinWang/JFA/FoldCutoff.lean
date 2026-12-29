import JabinWang.JFA.Boundary

/-!
# Compact exhaustions that respect identified faces

Near the cell only time and the unbounded coordinates are cut off.
The bounded displacement and bounded derivative of the folding map
preserve the decay required for drift fields of linear growth.
-/

namespace JabinWang.JFA.Boundary
open Set Filter
open scoped ContDiff Topology
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] (B : Boundary Y)

def cutoff (n : ℕ) : ℝ × Y → ℝ := radial n ∘ B.fold

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (B.cutoff n) :=
  (radial_smooth n).comp B.fold_smooth

theorem cutoff_glued (n : ℕ) : B.Glued (B.cutoff n) := B.glued_fold.comp _

theorem cutoff_mem (n : ℕ) (x : ℝ × Y) : B.cutoff n x ∈ Icc (0:ℝ) 1 :=
  radial_mem n (B.fold x)

theorem cutoff_limit (x : ℝ × Y) : Tendsto (fun n => B.cutoff n x) atTop (𝓝 1) :=
  radial_limit (B.fold x)

theorem cutoff_deriv_limit (x v : ℝ × Y) :
    Tendsto (fun n => fderiv ℝ (B.cutoff n) x v) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [radial_eventually (B.fold x)] with n hn
  have he : B.cutoff n =ᶠ[𝓝 x] (1 : ℝ × Y → ℝ) :=
    hn.comp_tendsto B.fold_smooth.continuous.continuousAt
  rw [he.fderiv_eq]
  simp

theorem fold_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ × Y, ‖w‖ ≤ ‖B.fold w‖ + C := by
  obtain ⟨C,hC⟩ := B.trim_compact.exists_bound_of_continuous B.trim_smooth.continuous
  have hc := (norm_nonneg _).trans (hC 0)
  refine ⟨C,hc,fun w => (norm_le_norm_sub_add w (0,B.trim (B.pos w.2))).trans ?_⟩
  apply add_le_add le_rfl
  rw [Prod.norm_def,norm_zero]
  exact max_le hc (hC _)

theorem cutoff_compact (n : ℕ) : HasCompactSupport (B.cutoff n) := by
  obtain ⟨C,_,hC⟩ := B.fold_bound
  obtain ⟨R,hR⟩ := (radial_compact (E := ℝ × Y) n).isCompact.isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R+C))
  intro w hw
  have hh := hR (show B.fold w ∈ tsupport (radial n) from subset_tsupport _ hw)
  rw [Metric.mem_closedBall,dist_zero_right] at hh ⊢
  exact (hC w).trans (add_le_add hh le_rfl)

theorem fold_deriv_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w v : ℝ × Y, ‖fderiv ℝ B.fold w v‖ ≤ D * ‖v‖ := by
  obtain ⟨D,hD⟩ := (B.trim_compact.fderiv ℝ).exists_bound_of_continuous
    (B.trim_smooth.continuous_fderiv (by simp))
  have hd := (norm_nonneg _).trans (hD 0)
  let P := B.pos.comp (ContinuousLinearMap.snd ℝ ℝ Y)
  refine ⟨1 + D * ‖P‖,by positivity,?_⟩
  intro w v
  have hf := (B.trim_smooth.differentiable (by simp) (P w)).hasFDerivAt.comp w P.hasFDerivAt
  have he := ((hasFDerivAt_id w).sub ((hasFDerivAt_const (0:ℝ) w).prodMk hf)).fderiv
  change fderiv ℝ B.fold w = _ at he
  rw [he,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply,add_mul,one_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [Prod.norm_def,norm_zero,ContinuousLinearMap.comp_apply,mul_assoc]
  exact max_le (by positivity) (((fderiv ℝ B.trim (P w)).le_opNorm (P v)).trans
    (mul_le_mul (hD _) (P.le_opNorm v) (norm_nonneg _) hd))

theorem cutoff_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (x v : ℝ × Y),
      ‖fderiv ℝ (B.cutoff n) x v‖ ≤ C * (‖v‖ / (1 + ‖x‖)) := by
  obtain ⟨A,hA,ha⟩ := radial_bound (ℝ × Y)
  obtain ⟨D,hD,hd⟩ := B.fold_deriv_bound
  obtain ⟨R,hR,hr⟩ := B.fold_bound
  refine ⟨A * (D * (1 + R)),by positivity,fun n x v => ?_⟩
  rw [cutoff, fderiv_comp _ ((radial_smooth n).differentiable (by simp) _)
    (B.fold_smooth.differentiable (by simp) _),ContinuousLinearMap.comp_apply,mul_assoc A]
  refine (ha _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hA)
  have hx : 1 + ‖x‖ ≤ (1 + R) * (1 + ‖B.fold x‖) :=
    by nlinarith [hr x,mul_nonneg hR (norm_nonneg (B.fold x))]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul (hd x v) hx (by positivity) (by positivity)).trans_eq ?_
  ring

end
end JabinWang.JFA.Boundary
