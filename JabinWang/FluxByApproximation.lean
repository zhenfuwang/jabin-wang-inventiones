import JabinWang.FluxDomination

/-!
# The weak mean-field equation along smooth kernel approximations

All terms are written as ordinary convolutions and Lebesgue integrals.
The limit is taken after integrating over space and time. Bounded
distributional divergence of F suffices for domination of its
components in the flux.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace ContDiff

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : KernelDistribution d} {L : ℕ → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}
  {σ c t M : ℝ} {φ : ℝ × Cell d → ℝ}

private theorem weighted_flux_limit {u : ℕ → ℝ × Cell d → ℝ} {v Q : ℝ × Cell d → ℝ}
    {g : Cell d → ℝ} (hr : Measurable (Function.uncurry r))
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 t), TorusSobolev (r s) M)
    (hQ : Continuous Q) (hm : ∀ n, Measurable (u n)) (hi : Integrable g (torusVolume d))
    (hb : ∀ s, TorusSobolev (r s) M → ∀ x n, ‖u n (s, x)‖ ≤ g x)
    (hc : ∀ s, TorusSobolev (r s) M → ∀ x, Tendsto (fun n => u n (s, x)) atTop (𝓝 (v (s, x)))) :
    BoundedTimeLimit t
      (fun n s => ∫ x, r s x * u n (s, x) * Q (s, x) ∂torusVolume d)
      (fun s => ∫ x, r s x * v (s, x) * Q (s, x) ∂torusVolume d) := by
  obtain ⟨C, hC⟩ := continuous_cell_bound hQ t
  refine BoundedTimeLimit.spatial
    (u := fun n z => r z.1 z.2 * u n z * Q z) (v := fun z => r z.1 z.2 * v z * Q z)
    (fun n => (hr.mul (hm n)).mul hQ.measurable)
    ((hi.const_mul (sobolevGradientBound d M)).mul_const C) ?_ ?_
  · filter_upwards [hs, hC] with s h hq
    obtain ⟨D, hd⟩ := torusSobolev_iff.mp h
    have hr' := hd.density.essential_bound hd.grad hd.weak.1
    filter_upwards [hq, ae_restrict_of_ae hr'] with x hx hrx
    intro n
    rw [norm_mul, norm_mul]
    have hg := hb s h x n
    exact mul_le_mul (mul_le_mul hrx hg (norm_nonneg _) (sobolevGradientBound_nonneg _ _)) hx
      (norm_nonneg _) (mul_nonneg (sobolevGradientBound_nonneg _ _) ((norm_nonneg _).trans hg))
  · filter_upwards [hs] with s h using ae_of_all _ fun x =>
      ((hc s h x).const_mul (r s x)).mul_const (Q (s, x))

theorem SmoothKernelApproximation.flux (h : SmoothKernelApproximation L κ)
    (ht : 0 ≤ t) (hr : TorusReferenceData r t c) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (σ : ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..t,
      cellFluxAction (r s) (functionVelocity (L n) F r e s) σ (fun x => φ (s, x))) atTop
      (𝓝 (∫ s in (0 : ℝ)..t,
        cellFluxAction (r s) (torusVelocity κ F r e s) σ (fun x => φ (s, x)))) := by
  obtain ⟨M, _, hs⟩ := hr.spatial
  obtain ⟨C, hb⟩ := h.convolution_bound M
  apply BoundedTimeLimit.integral _ ht
  unfold cellFluxAction
  refine BoundedTimeLimit.sum (fun j => BoundedTimeLimit.add ?_ (BoundedTimeLimit.const_mul ?_ σ))
  · have hi : Integrable (fun x => ⟪F x, e j⟫) (torusVolume d) :=
      hF.distributional.tests.integrable_inner measurable_id j
    refine weighted_flux_limit (u := fun n z => functionVelocity (L n) F r e z.1 j z.2)
      (v := fun z => torusVelocity κ F r e z.1 j z.2)
      hr.measurable hs (smooth_cell_partial hφ j).continuous ?_
      (hi.norm.add (integrable_const C)) ?_ (fun _ hq x => h.velocity hq he j x)
    · intro n
      simp only [functionVelocity_coordinate he]
      have hm : Measurable (fun z : (ℝ × Cell d) × Cell d => (z.1.1, z.1.2 - z.2)) := by fun_prop
      exact ((hF.measurable.comp_measurable measurable_snd).inner
        (stronglyMeasurable_const (b := e j))).measurable.add
          ((((h.smooth n j).1.continuous.measurable.comp measurable_snd).mul
            (hr.measurable.comp hm)).stronglyMeasurable.integral_prod_right'.measurable)
    · intro s hq x n
      simp only [functionVelocity_coordinate he, Pi.add_apply]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hb n _ hq j x))
  · have hd := (smooth_cell_partial (smooth_cell_partial hφ j) j).continuous
    simpa only [mul_one] using weighted_flux_limit
      (u := fun _ _ => 1) (v := fun _ => 1) hr.measurable hs hd
      (fun _ => measurable_const) (integrable_const (1 : ℝ))
      (fun _ _ _ _ => le_of_eq (norm_one)) (fun _ _ _ => tendsto_const_nhds)

/-- Equation (2) evaluated by one limit of a scalar integral per test. -/
def FluxEquationByApproximation (L : ℕ → Fin d → Cell d → ℝ) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ t : ℝ) : Prop :=
  ∀ φ : ℝ × Cell d → ℝ, ContDiff ℝ ∞ φ → SpacePeriodic φ → CompactTime t φ →
    Tendsto (fun n => -(∫ s in (0 : ℝ)..t,
      cellFluxAction (r s) (functionVelocity (L n) F r e s) σ (fun x => φ (s, x)))) atTop
      (𝓝 ((∫ s in (0 : ℝ)..t, ∫ x, r s x * deriv (fun q => φ (q, x)) s ∂torusVolume d) +
        (∫ x, r 0 x * φ (0, x) ∂torusVolume d)))

theorem SmoothKernelApproximation.flux_iff (h : SmoothKernelApproximation L κ)
    (ht : 0 ≤ t) (hr : TorusReferenceData r t c) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) :
    FluxEquationByApproximation L F r e σ t ↔ CompactFluxEquation κ F r e σ t := by
  constructor
  · intro ha ψ hd hp hc
    exact tendsto_nhds_unique (ha ψ hd hp hc) (h.flux ht hr he hF σ hd).neg
  · intro ha ψ hd hp hc
    have heq := ha ψ hd hp hc
    unfold FluxTestIdentity at heq
    rw [heq]
    exact (h.flux ht hr he hF σ hd).neg

end JabinWang
