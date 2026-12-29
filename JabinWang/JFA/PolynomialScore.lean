import JabinWang.JFA.ParticleMoment
import JabinWang.JFA.ParticleEstimate
import JabinWang.JFA.FlowBound

/-!
# Vanishing diffusion and the polynomial score hypothesis

Only the velocity component of the polynomial bound in Theorem 2 is
needed. It may hold almost everywhere for the phase volume. Absolute
continuity of the projected particle law transfers the bound to every
site. No change of law to a tensor product is made in this estimate.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {μ : Measure (Phase V)} [SigmaFinite μ] {S : ℝ → Phase V → V}
  {C k M R τ T B : ℝ} {d N : ℕ} {K : V → V → V}

/-- A polynomial bound on the reference velocity score. -/
def PolynomialScore (μ : Measure (Phase V)) (S : ℝ → Phase V → V) (k C T : ℝ) :=
  ∀ᵐ u ∂cylinder μ T, ‖S u.1 u.2‖ ≤ C * (1 + ‖u.2.1‖^k + ‖u.2.2‖^k)

/-- The sum in the moment assumption of Theorem 2. -/
def particleMoment (k : ℝ) (z : Fin N → Phase V) :=
  ∑ i, phaseMoment k (z i)

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] [MeasurableSpace V] in
theorem particleMoment_nonneg (k : ℝ) (z : Fin N → Phase V) : 0 ≤ particleMoment k z :=
  Finset.sum_nonneg fun _ _ => (phaseMoment_pos _ _).le

theorem particleMoment_measurable (N : ℕ) (hk : 0 ≤ k) :
    Measurable (particleMoment (V := V) (N := N) k) :=
  Finset.measurable_sum _ fun i _ => (phaseMoment_continuous hk).measurable.comp (measurable_pi_apply i)

variable {p : ℝ → (Fin N → Phase V) → ℝ} {U : ℝ → (Fin N → Phase V) → Fin N → V}

theorem PolynomialScore.transfer (hs : PolynomialScore μ S k C T)
    (p : ℝ → (Fin N → Phase V) → ℝ) :
    ∀ᵐ w ∂flow (iid μ N) p T,
      fisher 1 (tensorScore N S) w.1 w.2 ≤ 3*C^2 * particleMoment k w.2 := by
  have ha : ∀ i : Fin N, ∀ᵐ w ∂flow (iid μ N) p T,
      ‖S w.1 (w.2 i)‖ ≤ C * (1 + ‖(w.2 i).1‖^k + ‖(w.2 i).2‖^k) := by
    intro i
    have hh := ((projects_particles μ N).flow p (le_refl T) i).ae hs
    have hv (w : ℝ × (Fin N → Phase V)) : (particles N V).view i w = (w.1,w.2 i) := rfl
    simpa only [hv] using hh
  filter_upwards [ae_all_iff.mpr ha] with w hw
  unfold fisher dissipation tensorScore particleMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hw i) 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (score_moment k (w.2 i)) (sq_nonneg C)).trans_eq ?_
  ring

theorem KineticLaw.particle_moment (h : WeakLiouville μ K p U τ T)
    (e : OrthonormalBasis (Fin d) ℝ V) (hn : 0 < N) (hK : BoundedForce K M)
    (hk : 0 ≤ k) (hτ : τ ∈ Icc 0 R)
    (hi : Integrable (particleMoment k) (laws (iid μ N) p 0))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleMoment k) (laws (iid μ N) p t) ∧
    (∫ y, particleMoment k y ∂laws (iid μ N) p t) ≤
      momentFactor d k M R T * ∫ y, particleMoment k y ∂laws (iid μ N) p 0 :=
  h.moments e hk hK.nonneg hτ (fun s _ z i => hK.particleDrift_le Prod.fst hn s z i) ht hi

theorem PolynomialScore.fisher_of_moment (hs : PolynomialScore μ S k C T)
    (hm : Measurable (Function.uncurry S)) (hT : 0 ≤ T) (h : DensityPath (iid μ N) p T)
    (hk : 0 ≤ k) (hb : ∀ t ∈ Icc 0 T, Integrable (particleMoment k) (laws (iid μ N) p t) ∧
      (∫ y, particleMoment k y ∂laws (iid μ N) p t) ≤ B * N) :
    PathIntegrable (laws (iid μ N) p) (fisher 1 (tensorScore N S)) T ∧
    accumulated (laws (iid μ N) p) (fisher 1 (tensorScore N S)) T ≤ (3*C^2 * B * T) * N := by
  obtain ⟨hj,hj'⟩ := h.flow_bound hT (particleMoment_measurable _ hk)
    (particleMoment_nonneg _) hb
  let g := Function.uncurry (JFA.fisher 1 (tensorScore N S))
  have hg : Measurable g := by
    refine Finset.measurable_sum (f := fun i (w : ℝ × (Fin N → Phase V)) =>
      1 * ‖S w.1 (w.2 i)‖^2) Finset.univ (fun i _ => ?_)
    exact measurable_const.mul ((hm.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).norm.pow_const 2)
  have hu := hs.transfer p
  have hi' : Integrable g (flow (iid μ N) p T) := by
    refine (hj.const_mul (3*C^2)).mono' hg.aestronglyMeasurable (hu.mono fun w hw => ?_)
    change ‖dissipation 1 (tensorScore N S w.1) w.2‖ ≤ _
    rw [Real.norm_of_nonneg (dissipation_nonneg zero_le_one (tensorScore N S w.1) w.2)]
    exact hw
  refine ⟨h.path hi' hT,?_⟩
  change accumulated _ (Function.curry g) _ ≤ _
  rw [← h.integral hi' hT]
  refine (integral_mono_ae hi' (hj.const_mul (3*C^2)) hu).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ 3*C^2)).trans_eq (by ring)

theorem PolynomialScore.fisher (hs : PolynomialScore μ S k C T)
    (hm : Measurable (Function.uncurry S)) (hT : 0 ≤ T) (h : WeakLiouville μ K p U τ T)
    (e : OrthonormalBasis (Fin d) ℝ V) (hn : 0 < N) (hK : BoundedForce K M)
    (hk : 0 ≤ k) (hτ : τ ∈ Icc 0 R)
    (hi : Integrable (particleMoment k) (laws (iid μ N) p 0))
    (hb : (∫ y, particleMoment k y ∂laws (iid μ N) p 0) ≤ B * N) :
    PathIntegrable (laws (iid μ N) p) (fisher 1 (tensorScore N S)) T ∧
    accumulated (laws (iid μ N) p) (fisher 1 (tensorScore N S)) T ≤
      (3*C^2 * momentFactor d k M R T * B * T) * N := by
  have ha := hs.fisher_of_moment hm hT h.path hk (B := momentFactor d k M R T * B)
    (fun t ht => by
      obtain ⟨hi',hu⟩ := h.particle_moment e hn hK hk hτ hi ht
      exact ⟨hi',hu.trans ((mul_le_mul_of_nonneg_left hb
        (momentFactor_pos d k M R T).le).trans_eq (mul_assoc _ _ _).symm)⟩)
  simpa only [mul_assoc] using ha

end
end JabinWang.JFA
