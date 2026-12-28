import JabinWang.JointPinsker
import JabinWang.JointEntropy

/-!
# Full particle convergence with no uniform bounds on the viscosities
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped Topology ENNReal


variable {d : ℕ} {T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : ℕ → Cell d → E} {κ : ℕ → KernelDistribution d}
  {ρ : ∀ N, ℝ → (Fin N → Cell d) → ℝ} {w : ∀ N, Fin N → ℝ × (Fin N → Cell d) → E}
  {τ : ℕ → ℝ} {p : ∀ N, (Fin N → Cell d) → ℝ}

/-- All quantities are unnormalized. The last supremum ranges over
every marginal order and all ordered choices of particle indices. -/
structure JointEntropyConvergence (ρ : ∀ N, ℝ → (Fin N → Cell d) → ℝ)
    (w : ∀ N, Fin N → ℝ × (Fin N → Cell d) → E) (τ : ℕ → ℝ) (T : ℝ) : Prop where
  entropy : Tendsto (fun N => intervalAbsoluteKL (ρ N) T) atTop (𝓝 0)
  dissipation : Tendsto (fun N => ENNReal.ofReal (τ N) * totalFisher (ρ N) (w N) T)
    atTop (𝓝 0)
  joint : Tendsto (fun N => intervalJointError (ρ N) T) atTop (𝓝 0)
  marginals : Tendsto (fun N => ⨆ j : ℕ, intervalMarginalError j (ρ N) (fun _ _ => 1) T)
    atTop (𝓝 0)

omit [InnerProductSpace ℝ E] in
theorem JointEntropyConvergence.marginal (h : JointEntropyConvergence ρ w τ T) (j : ℕ → ℕ) :
    Tendsto (fun N => intervalMarginalError (j N) (ρ N) (fun _ _ => 1) T) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.marginals
    (fun _ => zero_le _) fun N => le_iSup_of_le (j N) le_rfl

/-- The field and the kernel can both depend on the number of particles.
Neither exchangeability nor a positive viscosity floor is needed. -/
theorem joint_incompressible (hT : 0 ≤ T)
    (hd : ∀ N, 0 < N → DivergenceFreeKernel (κ N))
    (h : ∀ N, 0 < N → ClosedEntropySolution (ρ N) (w N) e (F N) 0 (κ N) (τ N) T)
    (he : ∀ N, 0 < N → ρ N 0 =ᵐ[Measure.pi fun _ => torusVolume d] p N)
    (hi : Tendsto (fun N => absoluteKL (Measure.pi fun _ => torusVolume d) (p N))
      atTop (𝓝 0)) :
    JointEntropyConvergence ρ w τ T := by
  have ht : Tendsto (fun N => intervalAbsoluteKL (ρ N) T) atTop (𝓝 0) := by
    refine hi.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact ((h N hN).total_entropy (hd N hN) hT).trans
      (densityKL_congr (he N hN) (ae_eq_refl _)) |>.symm
  have hj : Tendsto (fun N => intervalJointError (ρ N) T) atTop (𝓝 0) := by
    refine tendsto_pinsker_zero ht ?_
    filter_upwards [eventually_gt_atTop 0] with N hN using (h N hN).joint_bound hN
  refine ⟨ht, ?_, hj, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [(h N hN).total_entropy (hd N hN) hT]
    exact (le_add_left le_rfl).trans
      ((h N hN).total_dissipation (hd N hN) (right_mem_Icc.mpr hT))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hj
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN using iSup_le (h N hN).all_marginals

end JabinWang
