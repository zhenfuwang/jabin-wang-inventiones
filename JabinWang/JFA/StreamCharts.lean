import JabinWang.JFA.FlightConsistency

/-!
# Compatibility of a wrapped stream with glued tests

A local identity becomes uniform for small time steps by compactness.
Only starting points in the closed position cell need to be considered.
The time and velocity bounds follow from compactness of the test support.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology
open Metric

variable {Y ι V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Coordinates ι Y V}
    {B : Boundary Y} {ψ : ℝ × Y → ℝ} {S : Set Y} {W : Y → Y}

theorem lift_germ (hg : B.Glued ψ) {A : Set Y} (ha : A.Finite) {y : Y}
    (hy : ∀ᶠ z in 𝓝 y, ∃ b ∈ A, W z = z+b ∧ B.rel y (y+b)) (t : ℝ) :
    ∀ᶠ z in 𝓝 (t,y), ψ (z.1,W z.2) = ψ z := by
  have he (b) : ∀ᶠ z in 𝓝 (t,y), B.rel y (y+b) → ψ (z.1,z.2+b) = ψ z := by
    by_cases h : B.rel y (y+b)
    · filter_upwards [hg _ _ h t] with z hz
      intro _
      rcases z with ⟨s,z⟩
      simpa using hz
    exact Eventually.of_forall fun _ h' => False.elim (h h')
  filter_upwards [(continuous_snd.tendsto (t,y)).eventually hy,
    ha.eventually_all.mpr (fun b _ => he b)] with z hz h
  obtain ⟨b,hb,hz,hr⟩ := hz
  rw [hz]
  exact h b hb hr

variable [FiniteDimensional ℝ Y]

theorem wrapped_step (hX : Inertial X) (hS : IsClosed S)
    (hW : ∀ y, X.move (W y) 0 = X.move y 0) {R : ℝ}
    (hb : ∀ y ∈ S, ‖y‖ ≤ max R ‖X.move y 0‖)
    (hs : HasCompactSupport ψ)
    (hg : ∀ y ∈ S, ∀ t, ∀ᶠ z in 𝓝 (t,y), ψ (z.1,W z.2) = ψ z) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ t : ℝ, ∀ y ∈ S,
      ψ (t,W (y + h • X.move y 0)) = ψ (t,y + h • X.move y 0) := by
  let U := fun z : ℝ × Y => (z.1,X.move z.2 0)
  have hc : Continuous U := continuous_fst.prodMk
    (X.continuous_move.comp (continuous_snd.prodMk continuous_const))
  obtain ⟨L,hL⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  let K := closedBall (0 : ℝ × Y) (max R L) ∩ (Prod.snd ⁻¹' S)
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right (hS.preimage continuous_snd)
  let F := fun p : ℝ × ℝ × Y => (p.2.1,p.2.2+p.1 • X.move p.2.2 0)
  have hf : Continuous F :=
    (continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).add
      (continuous_fst.smul (X.continuous_move.comp
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))))
  have hp : ∀ᶠ h in 𝓝 (0:ℝ), ∀ z ∈ K, ψ ((F (h,z)).1,W (F (h,z)).2) = ψ (F (h,z)) := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    have hm : Tendsto F (𝓝 (0,z)) (𝓝 z) := by simpa [F] using hf.tendsto (0,z)
    exact hm.eventually (hg _ hz.2 z.1)
  filter_upwards [hp] with h hh
  intro t y hy
  by_cases hz : (t,y) ∈ K
  · exact hh (t,y) hz
  have hn (z) (he : X.move z 0 = X.move y 0) : ψ (t,z) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hu := hL (t,z) hmem
    rw [show U (t,z) = (t,X.move y 0) by simp [U,he],Prod.norm_def] at hu
    apply hz
    refine ⟨?_,hy⟩
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le ((le_max_left _ _).trans (hu.trans (le_max_right _ _)))
      ((hb _ hy).trans (max_le_max le_rfl ((le_max_right _ _).trans hu)))
  exact (hn _ ((hW _).trans (hX h y))).trans (hn _ (hX h y)).symm


end
end JabinWang.JFA.Split
