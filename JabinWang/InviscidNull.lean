import JabinWang.InviscidCurrent

/-!
# Invariance under changes of kernel representatives

Only off-diagonal displacements occur in the weak particle equation
and the divergence term. They are absolutely continuous for every
prefix, including the final one. The Delort integrand on the diagonal
is zero for every choice of the velocity.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D D' : Cell d → ℝ}
  {K K' : Fin d → Cell d → ℝ} {τ t : ℝ} {μ : Measure (ℝ × (Fin N → Cell d))}

theorem functionKernel_congr (h : ∀ j, K j =ᵐ[volume] K' j) :
    functionKernel K = functionKernel K' := by
  funext j φ
  have hj : K j =ᵐ[torusVolume d] K' j := ae_restrict_of_ae (h j)
  exact integral_congr_ae (hj.mul (ae_eq_refl _))

theorem functionDivergence_congr (ha : RelativeAC μ) (h : D =ᵐ[volume] D') :
    functionDivergence μ D = functionDivergence μ D' := by
  unfold functionDivergence pairRow
  refine sum_congr rfl fun i _ => congrArg (· / (N : ℝ)) (sum_congr rfl fun l hl => ?_)
  exact integral_congr_ae ((ae_eq_refl _).mul (ha i l (ne_of_mem_erase hl).symm h))

omit [InnerProductSpace ℝ E] in
theorem EnergyPath.congr_div (hp : EnergyPath ρ w f D τ t) (h : D =ᵐ[volume] D') :
    EnergyPath ρ w f D' τ t := by
  refine ⟨hp.toProbabilityData, ?_⟩
  filter_upwards [hp.dissipation] with s hs
  have ha : RelativeAC (particleLaw (jointVolume N d) ρ s) :=
    fun i l hil => relative_ae_particleLaw ρ s i l hil
  unfold FunctionDissipation
  dsimp only
  rw [← functionDivergence_congr ha h]
  exact hs

theorem off_diagonal (ha : RelativeAC μ) (h : ∀ j, K j =ᵐ[volume] K' j) :
    ∀ᵐ z ∂μ, ∀ i l, i ≠ l → ∀ j, K j (z.2 i - z.2 l) = K' j (z.2 i - z.2 l) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun l => ?_
  by_cases hil : i = l
  · exact ae_of_all _ fun _ hne => (hne hil).elim
  exact (ae_all_iff.mpr fun j => ha i l hil (h j)).mono fun _ he _ => he

theorem jointDrift_congr (ha : RelativeAC μ) (h : ∀ j, K j =ᵐ[volume] K' j)
    (φ : ℝ × (Fin N → Cell d) → ℝ) : jointDrift K φ =ᵐ[μ] jointDrift K' φ := by
  filter_upwards [off_diagonal ha h] with z hz
  unfold jointDrift
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (· / (N : ℝ))
    (sum_congr rfl fun l hl => ?_)
  rw [hz i l (ne_of_mem_erase hl).symm j]

theorem delortDrift_congr (ha : RelativeAC μ) (h : ∀ j, K j =ᵐ[volume] K' j)
    (φ : ℝ × (Fin N → Cell d) → ℝ) : delortDrift K φ =ᵐ[μ] delortDrift K' φ := by
  filter_upwards [off_diagonal ha h] with z hz
  unfold delortDrift
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun i _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_)
  by_cases hil : i = l
  · subst l
    simp [delortPair, swapped]
  rw [delortPair, delortPair, hz i l hil j]

theorem JointEquation.congr_kernel (hp : JointEquation ρ e F K τ t)
    (h : ∀ j, K j =ᵐ[volume] K' j) : JointEquation ρ e F K' τ t := by
  intro φ hφ hv hc
  obtain ⟨hi, hj, he⟩ := hp φ hφ hv hc
  have ha : RelativeAC (particleLaw (jointVolume N d) ρ t) :=
    fun i l hil => relative_ae_particleLaw ρ t i l hil
  have hd := jointDrift_congr ha h φ
  refine ⟨hi, hj.congr hd, ?_⟩
  have hg : jointGenerator e F K τ φ =ᵐ[particleLaw (jointVolume N d) ρ t]
      jointGenerator e F K' τ φ := (ae_eq_refl _).add hd
  rw [← integral_congr_ae hg]
  exact he

theorem DelortEquation.congr_kernel (hp : DelortEquation ρ e F K τ t)
    (h : ∀ j, K j =ᵐ[volume] K' j) : DelortEquation ρ e F K' τ t := by
  intro φ hφ hc
  have ha : RelativeAC (particleLaw (jointVolume N d) ρ t) :=
    fun i l hil => relative_ae_particleLaw ρ t i l hil
  rw [← integral_congr_ae (delortDrift_congr ha h φ)]
  exact hp φ hφ hc

theorem JointSolution.congr_kernel (hp : JointSolution ρ w e F f K D τ t)
    (h : ∀ j, K j =ᵐ[volume] K' j) (hd : D =ᵐ[volume] D') : JointSolution ρ w e F f K' D' τ t :=
  ⟨hp.toEnergyPath.congr_div hd, hp.equation.congr_kernel h, hp.gradient⟩

end JabinWang.Inviscid
