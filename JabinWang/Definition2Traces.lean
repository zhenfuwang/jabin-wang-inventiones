import JabinWang.Theorem1Definition2

/-!
# Prescribed traces for Definition 2

Continuity against smooth joint tests suffices to identify the selected
density, even at exceptional times. The constant test first recovers the
mass and integrability of the prescribed value. No positivity or entropy
bound at that particular time is assumed.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology

variable {N d : ℕ} {t s c b : ℝ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {p p' : (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ} {B : ℝ → ℝ}

/-- An initially unspecified function agreeing with a unit-mass law on
all smooth tests is integrable and equal to that law almost everywhere. -/
theorem density_eq_of_smooth_pairings
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (he : ∀ φ, JointPeriodicTest φ →
      (∫ x, p x * φ x ∂Measure.pi (fun _ => torusVolume d)) =
        ∫ x, p' x * φ x ∂Measure.pi (fun _ => torusVolume d)) :
    p =ᵐ[Measure.pi (fun _ => torusVolume d)] p' := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have ht : JointPeriodicTest (fun _ : Fin N → Cell d => (1 : ℝ)) :=
    ⟨contDiff_const, fun _ _ => rfl, 1, fun _ => le_of_eq abs_one⟩
  have hm' : (∫ x, p' x ∂m) = 1 := by simpa only [mul_one, hm, m] using (he _ ht).symm
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable_of_integral_eq_one hm)
    (integrable_of_integral_eq_one hm') ?_
  intro S hS _
  let φ := S.indicator (fun _ => (1 : ℝ))
  have hb : ∀ x, |φ x| ≤ 1 := fun x => by by_cases hx : x ∈ S <;> simp [φ, hx]
  obtain ⟨ψ, hψ, ⟨C, hC⟩, hlim⟩ :=
    exists_jointPeriodicTest_seq (show Measurable φ from measurable_const.indicator hS) ⟨1, hb⟩
  have hi (f : (Fin N → Cell d) → ℝ) (hf : (∫ x, f x ∂m) = 1) :
      Tendsto (fun n => ∫ x, f x * ψ n x ∂m) atTop (𝓝 (∫ x in S, f x ∂m)) := by
    have hfi := integrable_of_integral_eq_one hf
    have hid : S.indicator f = fun x => f x * φ x := by
      funext x
      by_cases hx : x ∈ S <;> simp [φ, hx]
    rw [← integral_indicator hS, hid]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * C)
      (fun n => hfi.aestronglyMeasurable.mul (hψ n).1.continuous.aestronglyMeasurable)
      (hfi.norm.mul_const C) ?_ (hlim.mono fun x hx => hx.const_mul (f x))
    exact fun n => ae_of_all _ fun x => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hC n x)) (norm_nonneg _))
  exact tendsto_nhds_unique_of_eventuallyEq (hi _ hm) (hi _ hm')
    (Eventually.of_forall fun n => he _ (hψ n))

theorem ClosedTraces.eq_of_jointConvergence (h : ClosedTraces ρ q v t B)
    (hs : s ∈ Icc 0 t) (hc : JointConvergence ρ p (traceFilter t s)) :
    q s =ᵐ[Measure.pi (fun _ => torusVolume d)] p := by
  obtain ⟨l, hl, hle, hlim⟩ := h.essential hs
  refine density_eq_of_smooth_pairings (h.mass s hs) fun φ hφ => ?_
  exact tendsto_nhds_unique (hlim φ hφ.1.continuous.measurable hφ.2.2) ((hc φ hφ).mono_left hle)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E} {F : Cell d → E}
  {f : Cell d → ℝ} {κ : KernelDistribution d} {σ σN : ℝ} {S : Set ℝ}

/-- The estimate is valid for any prescribed essential trace. -/
theorem FirstOrder.Conclusion.at_trace (h : Conclusion ρ r w e F f κ t σ σN c S)
    (ht : 0 < t) (hr : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (hs : s ∈ Icc 0 t) (hc : JointConvergence ρ p (traceFilter t s)) :
    EntropyAt p (r s) (upper ρ r κ f t σ σN c s) := by
  obtain ⟨v, q, hv, _, _, _, _, hq, _⟩ := h.traces
  rw [← hv.eq_of_continuous ht hr hv.agree hs]
  exact (hq.estimate s hs).congr (hq.eq_of_jointConvergence hs hc) (ae_eq_refl _)

/-- In particular, the original joint law may have only weak continuity
against smooth tests. The terminal entropy is still finite and bounded. -/
theorem theorem1_definition2_continuous
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : WeakEntropySolution ρ w e F f κ σN t)
    (hrc : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (hρc : JointTraceContinuous ρ t) :
    ∀ s ∈ Icc 0 t, EntropyAt (ρ s) (r s) (FirstOrder.upper ρ r κ f t σ σN c s) := by
  have h := theorem1_definition2 hN ht hσ hσN hc e hκ hκ' hF hr heq hsol
  intro s hs
  exact h.at_trace ht hrc hs (fun φ hφ => (hρc φ hφ s hs).tendsto.mono_left (traceFilter_le _ _))

end JabinWang
