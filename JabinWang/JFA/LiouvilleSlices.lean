import JabinWang.JFA.GridFamily

/-!
# Compactness at the time slices of the particle approximation

All times and all bounded time intervals use the same probability
reference. Only the bound on its logarithmic moment depends on time.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] {N d : ℕ} {k M τ : ℝ}

theorem joint_power_le (hn : 0 < N) (hk : 0 < k) (z : Fin N → Phase V) :
    1 + ‖z‖^(2*k) ≤ particleMoment k z := by
  letI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => ‖z j‖)
  have he : ‖z‖ ≤ ‖z i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi
  refine (add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _) he
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk.le))).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => phaseMoment k (z j))
    (fun _ _ => (phaseMoment_pos _ _).le) (Finset.mem_univ i))
  change 1 + ‖z i‖^(2*k) ≤ phaseMoment k (z i)
  rw [Prod.norm_def,phaseMoment]
  rcases max_choice ‖(z i).1‖ ‖(z i).2‖ with h|h
  · rw [h]; exact le_add_of_nonneg_right (by positivity)
  rw [h,add_assoc]
  exact add_le_add le_rfl (le_add_of_nonneg_left (by positivity))

variable [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} [SigmaFinite dx] [dv.IsAddHaarMeasure]
    {D : Translations dx} {K : V → V → V} {p : (Fin N → Phase V) → ℝ}

theorem liouville_slices (P : PositionPower D) (e : OrthonormalBasis (Fin d) ℝ V)
    (hK : BoundedForce K M) (hn : 0 < N) (hτ : 0 ≤ τ) (hk : 0 < k)
    (hp : Density (iid (dx.prod dv) N) p) (hf : Integrable (boltz p) (iid (dx.prod dv) N))
    (hi : Integrable (particleMoment k) (lawOfDensity (iid (dx.prod dv) N) p))
    {m₀ : Measure (Fin N → Phase V)} [m₀.IsAddHaarMeasure]
    (hm : iid (dx.prod dv) N ≤ m₀) :
    ∃ G : Weighting (iid (dx.prod dv) N), ∀ T : ℝ, ∃ B : ℝ,
      SliceControl G (liouville D dv e τ hn hK).rule hp B T := by
  obtain ⟨G,hg,C,hC,hg'⟩ := polynomial_base hp hm hk
  refine ⟨G,fun T => ?_⟩
  obtain ⟨A,hA⟩ := P.uniform e hn hK hτ hk.le hp hi T
  have ht {q} (hq : Density (iid (dx.prod dv) N) q)
      (h : Moment (iid (dx.prod dv) N) q (particleMoment k) A) :
      Moment (iid (dx.prod dv) N) q G.logSq (A*C) :=
    h.dominate hq G.logSq_measurable G.logSq_nonneg hC fun y =>
      (hg' y).trans (mul_le_mul_of_nonneg_right (joint_power_le hn hk y) hC)
  let R := (liouville D dv e τ hn hK).rule
  refine ⟨A*C,hg,hf,?_,?_⟩
  · intro n t hT
    let l := cell (mesh n) t
    let r := R (mesh n)
    exact ⟨r.pre_density hp l,r.pre_finite hp hf l,r.entropy_pre hp hf l,
      ht (r.pre_density hp l) (hA (mesh n) (mesh_pos n) (mesh_le n) t hT).1⟩
  · intro n t hT
    let l := cell (mesh n) t
    let r := R (mesh n)
    exact ⟨r.post_density hp l,r.post_finite hp hf l,r.entropy_post hp hf l,
      ht (r.post_density hp l) (hA (mesh n) (mesh_pos n) (mesh_le n) t hT).2⟩

end
end JabinWang.JFA.Split
