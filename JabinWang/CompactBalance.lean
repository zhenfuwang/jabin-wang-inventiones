import JabinWang.RateProduct

/-!
# Equivalence of the single-test and time-slice particle equations

The forward implication applies the joint equation to a product with
a scalar time cutoff. For the converse choose a cutoff identically one
on the compact time support of the test.
-/

namespace JabinWang
open MeasureTheory Set Filter Finset
open scoped ContDiff RealInnerProductSpace

theorem CompactTime.cutoff {X : Type*} {φ : ℝ × X → ℝ} {t : ℝ}
    (h : CompactTime t φ) (ht : 0 < t) :
    ∃ η, EarlyTest t η ∧ (fun z => φ z * η z.1) = φ := by
  obtain ⟨A, hA, hs, hz⟩ := h
  obtain ⟨a, ha, hmax⟩ := (hA.insert 0).exists_isMaxOn (insert_nonempty _ _)
    (continuousOn_id (s := insert 0 A))
  obtain ⟨b, hb⟩ := (hA.insert 0).bddBelow
  have hat : a < t := (insert_subset_iff.mpr ⟨ht, hs⟩ : insert 0 A ⊆ Iio t) ha
  obtain ⟨v, hav, hvt⟩ := exists_between hat
  obtain ⟨u, hau, huv⟩ := exists_between hav
  let χ : ContDiffBump b := ⟨u - b, v - b, sub_pos.mpr ((hb ha).trans_lt hau),
    sub_lt_sub_right huv b⟩
  refine ⟨χ, ⟨χ.contDiff, χ.hasCompactSupport, ?_⟩, ?_⟩
  · rw [χ.tsupport_eq]
    intro q hq
    have hu : |q - b| ≤ v - b := by simpa [Metric.mem_closedBall, Real.dist_eq, χ] using hq
    exact lt_of_le_of_lt (sub_le_sub_iff_right b |>.mp ((le_abs_self _).trans hu)) hvt
  · funext z
    by_cases hq : z.1 ∈ A
    · have hq' : z.1 ∈ insert 0 A := mem_insert_of_mem _ hq
      have hqu : z.1 < u := lt_of_le_of_lt (hmax hq') hau
      have hχ : χ z.1 = 1 := χ.one_of_mem_closedBall (by
        simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hb hq')), χ]
          using hqu.le)
      rw [hχ, mul_one]
    · rw [show φ z = 0 from hz _ hq z.2, zero_mul]

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {t σN K : ℝ}
  {φ : ℝ × (Fin N → Cell d) → ℝ} {η : ℝ → ℝ}

namespace ParticleTestingData

theorem product_balance (h : ParticleTestingData ρ w e F t)
    (ht : 0 < t) (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hF : StronglyMeasurable F) (hk : KernelSplit κ W U K)
    (hφ : MovingConfiguration φ) (hη : EarlyTest t η) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    let μ := particleLaw m ρ t
    let ψ := fun z => φ z * η z.1
    let p := fun s => ∫ x, ρ s x * φ (s, x) ∂m
    (∫ z, regularParticleTest e F σN ψ z ∂μ) + particleInteraction μ κ e ψ +
      (∫ x, ρ 0 x * ψ (0, x) ∂m) = 0 ↔
      (∫ s in (0 : ℝ)..t, (p s - p 0) * deriv η s) =
        -(∫ s in (0 : ℝ)..t, particleRate ρ e F κ σN φ s * η s) := by
  intro m μ ψ p
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg h.mass
  have hp : IntervalIntegrable p volume 0 t :=
    (particleLaw_integral ht.le h.measurable h.nonneg
      (continuous_particle_integrable hφ.smooth.continuous)).2
  have hd := hη.smooth.continuous_deriv (by simp)
  have hd' := hd.intervalIntegrable (μ := volume) 0 t
  have hpd := hp.mul_continuousOn hd.continuousOn
  obtain ⟨_, hi, hr⟩ := h.rate (σN := σN) ht he hn hF hk (hφ.mul_time hη.smooth) (hη.product φ)
  let g := particleRate ρ e F κ σN φ
  have hg : (fun s => particleRate ρ e F κ σN ψ s) =ᵐ[volume.restrict (uIoc 0 t)]
      fun s => p s * deriv η s + g s * η s := by
    rw [uIoc_of_le ht.le, restrict_Ioc_eq_restrict_Icc]
    exact h.rate_mul he hk hφ hη.smooth
  have hgi : IntervalIntegrable (fun s => g s * η s) volume 0 t := by
    refine (hi.sub hpd).congr_ae ?_
    filter_upwards [hg] with s hs
    exact sub_eq_of_eq_add' hs
  have h0 : (∫ x, ρ 0 x * ψ (0, x) ∂m) = p 0 * η 0 := by
    simp only [ψ, p, ← mul_assoc, integral_mul_const]
  erw [hr, intervalIntegral.integral_congr_ae_restrict hg,
    intervalIntegral.integral_add hpd hgi, h0]
  simp only [sub_mul]
  erw [intervalIntegral.integral_sub hpd (hd'.const_mul (p 0)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.smooth.differentiable (by simp) x) hd',
    hη.terminal]
  unfold g
  constructor <;> intro hh <;> linarith only [hh]

/-- With the particle testing data, the two presentations of the
distributional equation are equivalent. The individual pair limits
follow from the same data. -/
theorem equation_iff (h : ParticleTestingData ρ w e F t)
    (ht : 0 < t) (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hF : StronglyMeasurable F) (hk : KernelSplit κ W U K) :
    CompactParticleEquation ρ e F κ σN t ↔ InteriorParticleEquation ρ e F κ σN t := by
  constructor
  · intro hc ψ hψ η hη
    exact (h.product_balance ht he hn hF hk hψ hη).mp
      (hc _ (hψ.mul_time hη.smooth) (hη.product ψ)).2
  · intro hi ψ hψ hc
    refine ⟨(h.rate ht he hn hF hk hψ hc).1, ?_⟩
    obtain ⟨χ, hχ, heq⟩ := hc.cutoff ht
    have hb := (h.product_balance (σN := σN) ht he hn hF hk hψ hχ).mpr (hi ψ hψ χ hχ)
    dsimp only at hb
    have h0 (x) : ψ (0, x) * χ 0 = ψ (0, x) := congrFun heq (0, x)
    simpa only [heq, h0] using hb

end ParticleTestingData
end JabinWang
