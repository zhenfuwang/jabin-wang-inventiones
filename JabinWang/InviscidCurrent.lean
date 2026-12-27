import JabinWang.DelortEquation

/-!
# The external current from the two compact particle equations

The only field action used in this argument is finiteness of the
regular part on each smooth joint test with compact time support.
Restricting a cutoff to a strict prefix recovers the action of
arbitrary smooth spatial tests. The sine and cosine tests then
recover each component of the original field.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {τ t A : ℝ}

/-- Either weak formulation may be used in the odd case. -/
def ParticleEquation (ρ : ℝ → (Fin N → Cell d) → ℝ) (e : Fin d → E) (F : Cell d → E)
    (K : Fin d → Cell d → ℝ) (τ t : ℝ) : Prop :=
  FunctionParticleEquation ρ e F K τ t ∨
    (∃ A, OddVelocity K A ∧ DelortEquation ρ e F K τ t)

def FieldCurrent (ρ : ℝ → (Fin N → Cell d) → ℝ) (F : Cell d → E) (t : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N,
    Integrable (fun z => F (z.2 i)) (particleLaw (jointVolume N d) ρ s)

structure Solution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (τ t : ℝ) : Prop extends EnergyPath ρ w f D τ t where
  equation : ParticleEquation ρ e F K τ t
  gradient : DiffusiveGradient ρ w e τ t

theorem Solution.of_function (h : FunctionEntropySolution ρ w e F f K D τ t) :
    Solution ρ w e F f K D τ t :=
  ⟨⟨h.toProbabilityData, h.dissipation⟩, Or.inl h.equation,
    fun _ => ⟨h.gradient, h.measurableGradient⟩⟩

theorem Solution.of_delort (h : DelortSolution ρ w e F f K D τ t) (ho : OddVelocity K A) :
    Solution ρ w e F f K D τ t :=
  ⟨h.toEnergyPath, Or.inr ⟨A, ho, h.equation⟩, h.gradient⟩

theorem Solution.joint (h : Solution ρ w e F f K D τ t) (he : Orthonormal ℝ e)
    (hm : ∀ j, Measurable (K j)) : JointSolution ρ w e F f K D τ t := by
  refine ⟨h.toEnergyPath, ?_, h.gradient⟩
  rcases h.equation with ha|⟨_, ho, hd⟩
  · exact joint_of_function he ha
  · exact hd.joint h.toProbabilityData ho hm

theorem ParticleEquation.regular (h : ParticleEquation ρ e F K τ t)
    {φ : ℝ × (Fin N → Cell d) → ℝ} (hφ : MovingConfiguration φ) (hc : CompactTime t φ) :
    Integrable (regularParticleTest e F τ φ) (particleLaw (jointVolume N d) ρ t) := by
  rcases h with ha|⟨_, _, hd⟩
  · exact (ha.2 _ hφ hc).1
  · exact (hd _ hφ hc).1

theorem ParticleEquation.actions (h : ParticleEquation ρ e F K τ t) (hp : ProbabilityData ρ t) :
    FiniteExternalActions ρ F e t := by
  intro ψ hψ
  apply ae_Icc_of_interior
  intro u hu
  obtain ⟨η, hη, h1⟩ := early_cutoff hu.1.le hu.2
  let μ := particleLaw (jointVolume N d) ρ t
  haveI : IsFiniteMeasure μ := hp.spacetime_finite le_rfl
  let g := fun z : ℝ × (Fin N → Cell d) => ψ z.2
  let φ := fun z => g z * η z.1
  have hg : MovingConfiguration g := ⟨hψ.1.comp contDiff_snd, fun _ => hψ.2.1⟩
  have hφ := hg.mul_time hη.smooth
  have ht : Integrable (fun z => deriv (fun s => φ (s, z.2)) z.1 +
      τ * jointLaplacian (fun x => φ (z.1, x)) z.2) μ :=
    continuous_particle_integrable (hφ.time.add (continuous_const.mul hφ.laplacian))
  have hi := (h.regular hφ (hη.product g)).sub ht
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  refine (hi.mono_measure (particleLaw_mono _ ρ (hs.2.trans hu.2.le))).congr ?_
  filter_upwards [particleLaw_time (jointVolume N d) ρ s] with z hz
  have he : η z.1 = 1 := (h1 _ (Icc_subset_Icc_right hs.2 hz)).eq_of_nhds
  simp only [Pi.sub_apply, regularParticleTest, add_sub_cancel_left, movingTest, φ, g,
    configuration_grad_mul_const hψ, he, one_smul]

theorem ParticleEquation.field (e : OrthonormalBasis (Fin d) ℝ E)
    (h : ParticleEquation ρ e F K τ t) (hp : ProbabilityData ρ t)
    (hm : StronglyMeasurable F) : FieldCurrent ρ F t := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  apply ae_all_iff.mpr
  intro i
  have hπ : Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  filter_upwards [externalTests_of_ae hπ ((h.actions hp).coordinate i)] with s hs
  exact (integrable_norm_iff (hm.comp_measurable hπ).aestronglyMeasurable).mp
    (hs.integrable_norm hπ hm hn)

end JabinWang.Inviscid
