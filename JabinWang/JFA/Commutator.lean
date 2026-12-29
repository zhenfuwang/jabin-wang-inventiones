import JabinWang.JFA.KineticConvolution

/-!
# Commutator estimate for kinetic transport

We do not need a modulus of continuity for the bounded force. Uniform
control uses only the velocity displacement within the ball and the
force bound. Convergence uses differentiation of the three locally
integrable functions X, G and the full transport term.
-/

namespace JabinWang.JFA
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {m : Measure (Point V)} [m.IsAddHaarMeasure]
  {a : ℝ → Phase V → V} {X G : Point V → V} {r T B M : ℝ}

/-- The transport term in the nonconservative formulation of Vlasov. -/
def transportTerm (a : ℝ → Phase V → V) (X G : Point V → V) (u : Point V) : ℝ :=
  ⟪X u,u.2.2⟫ + ⟪G u,a u.1 u.2⟫

/-- Commutator with coefficients evaluated at the original point. -/
def commutator (m : Measure (Point V)) (hr : 0 < r) (a : ℝ → Phase V → V)
    (X G : Point V → V) (u x : Point V) :=
  ⟪smoothAt m hr X x,u.2.2⟫ + ⟪smoothAt m hr G x,a u.1 u.2⟫ -
    smoothAt m hr (transportTerm a X G) x

theorem commutator_eq (hr : 0 < r) (hX : LocallyIntegrable X m)
    (hG : LocallyIntegrable G m) (hR : LocallyIntegrable (transportTerm a X G) m)
    (u x : Point V) :
    commutator m hr a X G u x =
      smoothAt m hr (fun y => ⟪X y,u.2.2 - y.2.2⟫ + ⟪G y,a u.1 u.2 - a y.1 y.2⟫) x := by
  have h1 := (smoothAt_integrable hr hX x).inner_const (𝕜 := ℝ) u.2.2
  have h2 := (smoothAt_integrable hr hG x).inner_const (𝕜 := ℝ) (a u.1 u.2)
  have h3 := smoothAt_integrable hr hR x
  unfold commutator
  simp_rw [smoothAt_eq]
  rw [real_inner_comm, real_inner_comm (a u.1 u.2),
    ← integral_inner (𝕜 := ℝ) (smoothAt_integrable hr hX x),
    ← integral_inner (𝕜 := ℝ) (smoothAt_integrable hr hG x)]
  simp_rw [real_inner_comm _ u.2.2,real_inner_comm _ (a u.1 u.2)]
  rw [← integral_add h1 h2]
  have h12 := h1.add h2
  simp only [Pi.add_def] at h12
  rw [← integral_sub h12 h3]
  apply integral_congr_ae
  refine ae_of_all m fun y => ?_
  simp only [transportTerm, inner_sub_right, real_inner_smul_left,smul_eq_mul]
  ring

theorem commutator_bound (hT : 0 < T) (hB : 0 ≤ B)
    (hX : LocallyIntegrable X m) (hG : LocallyIntegrable G m)
    (hR : LocallyIntegrable (transportTerm a X G) m)
    (hbx : ∀ᵐ y ∂m, ‖X y‖ ≤ B) (hbg : ∀ᵐ y ∂m, ‖G y‖ ≤ B)
    (ha : ∀ s ∈ Icc 0 T, ∀ z, ‖a s z‖ ≤ M)
    {u : Point V} (hu : u.1 ∈ Icc 0 T) (j : ℕ) :
    ‖commutator m (radius_pos hT j) a X G u (inward T j u)‖ ≤ B * T + B * (2*M) := by
  rw [commutator_eq _ hX hG hR]
  apply smoothAt_bound_ae
  filter_upwards [hbx,hbg] with y hyx hyg
  intro hy
  have hyt := (inward_closed hT hu j (ball_subset_closedBall hy)).1
  have hv : ‖u.2.2 - y.2.2‖ ≤ T := by
    rw [← dist_eq_norm_sub']
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq] at hy
    have hd : dist y.2.2 u.2.2 < 2 * radius T j := (max_lt_iff.mp (max_lt_iff.mp hy).2).2
    linarith [radius_le hT j]
  have hf : ‖a u.1 u.2 - a y.1 y.2‖ ≤ 2*M :=
    (norm_sub_le _ _).trans ((add_le_add (ha _ hu _) (ha _ hyt _)).trans_eq (two_mul M).symm)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [Real.norm_eq_abs]
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hyx hv (norm_nonneg _) hB)
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hyg hf (norm_nonneg _) hB)

theorem commutator_limit (hT : 0 < T) (hX : LocallyIntegrable X m)
    (hG : LocallyIntegrable G m) (hR : LocallyIntegrable (transportTerm a X G) m) :
    ∀ᵐ u ∂m, u.1 ∈ Icc 0 T →
      Tendsto (fun j => commutator m (radius_pos hT j) a X G u (inward T j u))
        atTop (𝓝 0) := by
  filter_upwards [smoothAt_lebesgue (radius_pos hT) (radius_limit T) hX,
    smoothAt_lebesgue (radius_pos hT) (radius_limit T) hG,
    smoothAt_lebesgue (radius_pos hT) (radius_limit T) hR] with u hx hg hr
  intro hu
  have h1 := (hx _ (inward_dist hu)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := u.2.2))
  have h2 := (hg _ (inward_dist hu)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := a u.1 u.2))
  have h3 := (h1.add h2).sub (hr _ (inward_dist hu))
  simpa only [commutator,transportTerm,sub_self] using h3

end
end JabinWang.JFA
