import JabinWang.TraceDissipation

/-!
# Closing the entropy inequality on a representative

The finite initial entropy case gives genuine limits of the singular
actions and finite Fisher information on every initial interval, even
for the input density. For the traces, it also gives (8) at every time.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite quantities at one endpoint, including the two singular actions. -/
structure DissipationAt (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σN s : ℝ) : Prop where
  entropy : Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d)
  fisher : FisherData ρ w s
  dissipation : KernelDissipation ρ w f κ σN s
  drift : ∀ φ, MovingConfiguration φ → PairLimits (particleLaw (Measure.pi fun _ => torusVolume d)
    ρ s) κ e (movingTest e φ)
  divergence : DivergenceLimits (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) κ

/-- Definition 2 on a choice of traces. Inequality (8) now holds at
all times. The finite case records the meaning of each real integral. -/
structure ClosedEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (σN t : ℝ) : Prop extends CompactEntropySolution ρ w e F f κ σN t where
  nonneg : ∀ s x, 0 ≤ ρ s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1
  inequality : ∀ s ∈ Icc 0 t, ExtendedDissipation ρ w f κ σN s
  finiteAt : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞ →
    ∀ s ∈ Icc 0 t, DissipationAt ρ w e f κ σN s

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t s σN : ℝ}

/-- The full space-time law of the original density, with no prescribed
representative and no restriction of the test at the final time. -/
theorem CompactEntropySolution.limits_closed (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : CompactEntropySolution ρ w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) (hs : s ∈ Icc 0 t) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    FisherData ρ w s ∧ (∀ φ, MovingConfiguration φ → PairLimits μ κ e (movingTest e φ)) ∧
      DivergenceLimits μ κ := by
  obtain ⟨q, hv, hq⟩ := (weakEntropySolution_iff ht.le e.orthonormal).mp
    (h.finite ht hσ e hk hd hF.measurable h0)
  have hsplit := kernelSplit_chosen hk hd
  have hf := (hq.fisher_closed ht hσ e.orthonormal hsplit
    (mul_nonneg (by norm_num) (kernelNorm_nonneg κ)) hF).restrict hs.2
  refine ⟨hv.symm.fisher hs.2 hf, ?_⟩
  rw [hv.law hs.2]
  exact hq.testing.limitsAt e.orthonormal hsplit hs hf

/-- A normalized trace representative inherits (8) without any exceptional
times. The weak gradient is unchanged. -/
theorem CompactEntropySolution.closed (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : CompactEntropySolution ρ w e F f κ σN t)
    (hv : ParticleVersion ρ q t) (hp : ∀ s x, 0 ≤ q s x)
    (hm : ∀ s ∈ Icc 0 t, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hlim : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞ →
      ∀ s ∈ Icc 0 t, EssentialCluster ρ (q s) t s) : ClosedEntropySolution q w e F f κ σN t := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have he : absoluteKL m (ρ 0) = absoluteKL m (q 0) :=
    densityKL_congr hv.initial (ae_eq_refl _)
  have hq := h.congr hv
  by_cases h0 : absoluteKL m (ρ 0) = ∞
  · have hq0 := he.symm.trans h0
    exact ⟨hq, hp, hm, fun _ _ => extendedDissipation_of_infinite hq0, fun hfin => (hfin hq0).elim⟩
  have hi := (h.finite ht hσ e hk hd hF.measurable h0).normalized ht.le e.orthonormal hv hp hm
  have hsplit := kernelSplit_chosen hk hd
  have hf := hi.fisher_closed ht hσ e.orthonormal hsplit
    (mul_nonneg (by norm_num) (kernelNorm_nonneg κ)) hF
  have ha (s) (hs : s ∈ Icc 0 t) : DissipationAt q w e f κ σN s := by
    obtain ⟨hent, hdis⟩ := hi.dissipation_at e.orthonormal hsplit hF hf hs
      ((hlim h0 s hs).congr hv.agree)
    have hf' := hf.restrict hs.2
    obtain ⟨hd, hl⟩ := hi.testing.limitsAt e.orthonormal hsplit hs hf'
    exact ⟨hent, hf', hdis, hd, hl⟩
  refine ⟨hq, hp, hm, fun s hs => ?_, fun _ => ha⟩
  have hq0 : absoluteKL m (q 0) ≠ ∞ := he ▸ h0
  have hs' := ha s hs
  exact (extendedDissipation_iff hσ hq.toProbabilityData hq0 hs.2 (ae_of_all _ (hp s))
    (hm s hs) hs'.fisher.measurable).mpr ⟨hs'.entropy, hs'.fisher, hs'.dissipation⟩

end JabinWang
