import JabinWang.Theorem1NegativeSobolev

/-!
# Incompressible transport and the uniform reference

When both divergences vanish, the uniform density solves the reference
equation. The entropy dissipation inequality then gives the sharp bound
by the initial entropy. This argument for Theorem 1 needs no essential
bound on the external field or weighted square integrability of the drift.
-/

namespace JabinWang.Examples
open MeasureTheory Set InteractionFields

variable {d N : ℕ} {κ : KernelDistribution d}

/-- Choose a split with identically zero vector part for a divergence-free kernel. -/
theorem incompressible_split (hκ : NegSobolev κ)
    (hd : ∀ φ, PeriodicTest φ → kernelDiv κ () φ = 0) :
    ∃ W, KernelSplit κ W 0 (2 * negativeNorm κ) := by
  obtain ⟨A, ⟨hA, V, hV, hv⟩, hA'⟩ := hκ.near
  have h (i j : Fin d) := by
    letI : Nonempty (Fin d) := ⟨i⟩
    exact periodic_zero_version hA (hv i j).1 (hv i j).2.1 (hv i j).2.2
  choose W hm hp hb hz he using h
  refine ⟨W, hm, hp, fun i j x => (hb i j x).trans hA', hz,
    fun _ => measurable_const, fun _ _ _ => rfl, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro i x
    simpa using hA.trans hA'
  · simp
  · intro i φ hφ
    rw [hV i φ hφ]
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ =>
      integral_congr_ae ((he i j).symm.mul (ae_eq_refl (cellPartial j φ))))
  · intro φ hφ
    simp [hd φ hφ]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {t σN : ℝ}

/-- A uniform reference and vanishing divergences remove the interaction
and viscosity errors from the bound, even at exceptional times. -/
theorem theorem1_uniform (hN : 0 < N) (ht : 0 < t) (hσ : 0 ≤ σN)
    (he : Orthonormal ℝ e) (F : Cell d → E) (W : Fin d → Fin d → Cell d → ℝ) :
    let P := kernelFields W 0 0 0
    let R := singularReference F 0 0 W 0 (fun _ _ => 1) 0 P e
    SingularEntropySolution ρ (fun _ _ => 1) w e P R σN t →
    ∃ q, JointLimit ρ q t ∧ JointTraceContinuous q t ∧
      q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
      ∀ s ∈ Icc 0 t, particleEntropy (torusVolume d) (q s) (fun _ => 1) ≤
        particleEntropy (torusVolume d) (ρ 0) (fun _ => 1) := by
  intro P R h
  let m := Measure.pi fun _ : Fin N => torusVolume d
  have hd : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      logPairing m (ρ s) (ρ s) ≤ logPairing m (ρ 0) (ρ 0) := by
    have hdiss := (h.onTests he).dissipation
    unfold EntropyDissipation at hdiss
    filter_upwards [hdiss] with s hs
    refine (le_add_of_nonneg_right (mul_nonneg hσ
      (scoreEnergy_nonneg (particleLaw m ρ s) (densityScore ρ w)))).trans ?_
    simpa [R, P, singularReference, boundedDiv, liftSum, empiricalDivergence,
      scoreCross, empiricalPotential, kernelFields, empiricalRowMean, m] using hs
  have hu : UniformParticleEntropy ρ t := ⟨logPairing m (ρ 0) (ρ 0), h.entropy.and hd⟩
  have ha : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleEntropy (torusVolume d) (ρ s) (fun _ => 1) ≤
      particleEntropy (torusVolume d) (ρ 0) (fun _ => 1) := by
    filter_upwards [hd] with s hs
    simpa [particleEntropy, normalizedRelativeEntropy, productDensity, logPairing, m] using
      div_le_div_of_nonneg_right hs (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hw := h.joint.balance ht h.measurable h.nonneg h.mass
  obtain ⟨q, hq, h₀, heq, _, hb⟩ := hw.representative_bound (r := fun _ _ => 1)
    (B := fun _ => particleEntropy (torusVolume d) (ρ 0) (fun _ => 1))
    hN ht h.measurable h.nonneg h.mass hu
    (fun _ _ => ⟨fun _ => zero_lt_one, measurable_const, by simp⟩)
    continuousOn_const ⟨0, by simp⟩ continuousOn_const ha
  exact ⟨q, hq, hq.jointTraceContinuous ht, h₀, heq, fun s hs => (hb s hs).2⟩

end JabinWang.Examples
