import JabinWang.Proposition1Closed
import JabinWang.Proposition1Ten

/-!
# Proposition 1, existence with estimates (8), (9) and (10)
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ}

/-- The product exists for each pair. The normalized bound holds after
averaging over the first label and for each individual pair under symmetry. -/
structure ParticlePairBounds (p : (Fin N → Cell d) → ℝ) (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (σ s : ℝ)
    (φ : ℝ → (Fin 2 → Cell d) → ℝ) : Prop where
  product : ∀ a : Fin 2 ↪ Fin N, PairProduct (marginalLaw ρ s a) φ κ
  average :
    let R := 1 + s + fisherBudget N (logPairing (Measure.pi fun _ => torusVolume d) p p) κ f σ s
    ∀ A : Fin N → (Fin 2 ↪ Fin N), (∀ i, A i 0 = i) →
      (∑ i, pairKernelNorm (marginalLaw ρ s (A i)) φ κ) / N ≤ frobeniusNegativeNorm κ * R
  individual : ExchangeableDensity (torusVolume d) p →
    let R := 1 + s + fisherBudget N (logPairing (Measure.pi fun _ => torusVolume d) p p) κ f σ s
    ∀ a : Fin 2 ↪ Fin N, pairKernelNorm (marginalLaw ρ s a) φ κ ≤ frobeniusNegativeNorm κ * R ∧
      1 / frobeniusNegativeNorm κ * pairKernelNorm (marginalLaw ρ s a) φ κ ≤ R

/-- One representative and one gradient witness serve for the whole
closed interval and for all two-particle tests. -/
structure Proposition1Solution (p : (Fin N → Cell d) → ℝ)
    (ρ : ℝ → (Fin N → Cell d) → ℝ) (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (σ σN T : ℝ) : Prop extends ClosedEntropySolution ρ w e F f κ σN T where
  initial_law : ρ 0 =ᵐ[Measure.pi fun _ => torusVolume d] p
  symmetric : ExchangeableDensity (torusVolume d) p →
    ∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume d) (ρ s)
  traces : ∃ B, ClosedTraces ρ ρ (fun _ _ => 1) T (fun _ => B)
  limit : JointLimit ρ ρ T
  equation_at : ∀ s ∈ Icc 0 T, ParticleEquationAt ρ ρ e F κ σN s
  nine :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    ∀ s ∈ Icc 0 T, DissipationAt ρ w e f κ σN s ∧
      (∫ x, ρ s x * Real.log (ρ s x) ∂m) +
        σN / 2 * (∑ i, ∫ z, ‖w i z‖ ^ 2 / ρ z.1 z.2 ∂(volume.restrict (Ioc 0 s)).prod m) ≤
      (∫ x, p x * Real.log (p x) ∂m) +
        N * s * frobeniusNegativeNorm (kernelDiv κ) ^ 2 / (2 * σ) + N * s * divergenceSize f
  ten : ∀ {φ : ℝ → (Fin 2 → Cell d) → ℝ} {D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ}
    {M : ℝ → ℝ}, PairSobolev φ D M T → ∀ s ∈ Icc 0 T, ParticlePairBounds p ρ κ f σ s φ

theorem initial_logPairing_congr {q : (Fin N → Cell d) → ℝ}
    (hp : q =ᵐ[Measure.pi fun _ => torusVolume d] p) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    logPairing m q q = logPairing m p p := by
  intro m
  apply integral_congr_ae
  filter_upwards [hp] with x hx using congrArg (fun r => r * Real.log r) hx

/-- The entropy and Fisher estimate follows from the endpoint data
without testing the transport equation again. -/
theorem ParticleTestingData.nine
    {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
    {e : Fin d → E} {s : ℝ}
    (h : ParticleTestingData ρ w e F T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hp : ρ 0 =ᵐ[Measure.pi fun _ => torusVolume d] p)
    (hs : s ∈ Icc 0 T) (hu : DissipationAt ρ w e f κ σN s) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    (∫ x, ρ s x * Real.log (ρ s x) ∂m) +
      σN / 2 * (∑ i, ∫ z, ‖w i z‖ ^ 2 / ρ z.1 z.2 ∂(volume.restrict (Ioc 0 s)).prod m) ≤
    (∫ x, p x * Real.log (p x) ∂m) +
      N * s * frobeniusNegativeNorm (kernelDiv κ) ^ 2 / (2 * σ) + N * s * divergenceSize f := by
  intro m
  have hb := h.production hs hσ hle he hk hd hF hu.fisher hu.dissipation
  dsimp only at hb
  rw [scoreEnergy_densityScore h.measurable h.nonneg] at hb
  refine hb.trans_eq ?_
  rw [initial_logPairing_congr hp, productionRate, mul_add, ← mul_div_assoc, ← add_assoc]
  rfl

theorem ParticleTestingData.probabilityData
    {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
    {e : Fin d → E} (h : ParticleTestingData ρ w e F T) (hT : 0 ≤ T) : ProbabilityData ρ T :=
  ⟨h.measurable,⟨ae_of_all _ (h.nonneg 0),h.mass 0 (left_mem_Icc.mpr hT)⟩,
    (ae_restrict_mem measurableSet_Icc).mono fun s hs =>
      ⟨ae_of_all _ (h.nonneg s),h.mass s hs⟩⟩

/-- One endpoint Fisher bound suffices for all the products in (10).
Exchangeability enters only for the individual estimate. -/
theorem ParticleTestingData.ten
    {φ : ℝ → (Fin 2 → Cell d) → ℝ} {D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ} {M : ℝ → ℝ}
    {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
    {e : Fin d → E} {s : ℝ}
    (h : ParticleTestingData ρ w e F T) (hN : 0 < N) (hσ : 0 < σ) (hle : σ ≤ σN)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hp : ρ 0 =ᵐ[Measure.pi fun _ => torusVolume d] p)
    (hT : 0 ≤ T)
    (hx : ExchangeableDensity (torusVolume d) p → ExchangeableOn ρ T)
    (hφ : PairSobolev φ D M T) (hs : s ∈ Icc 0 T) (hu : DissipationAt ρ w e f κ σN s) :
    ParticlePairBounds p ρ κ f σ s φ := by
  have hv : ParticleVersion ρ ρ T :=
    ⟨h.measurable,h.measurable,ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩
  have hb := h.score_bound hN hσ hle he hk hd hF hs hu
  dsimp only at hb
  rw [initial_logPairing_congr hp] at hb
  obtain ⟨hr,hu',ha⟩ := h.pair_average hv hN he hk hd hφ hs hu.fisher hb
  exact ⟨hu',ha,fun hh => (hx hh).pair_of_average (h.probabilityData hT) hs hr ha⟩

/-- Recover (9) and (10) from a given solution with traces on the closed
interval. The boundedness of the external velocity used for constructing
a solution is unnecessary for this implication. -/
theorem ClosedEntropySolution.proposition1
    {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞)
    (h : ClosedEntropySolution ρ w e F f κ σN T)
    (hp : ρ 0 =ᵐ[Measure.pi fun _ => torusVolume d] p)
    (hx : ExchangeableDensity (torusVolume d) p →
      ∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume d) (ρ s))
    (htr : ∃ B, ClosedTraces ρ ρ (fun _ _ => 1) T (fun _ => B))
    (hl : JointLimit ρ ρ T)
    (heq : ∀ s ∈ Icc 0 T, ParticleEquationAt ρ ρ e F κ σN s) :
    Proposition1Solution p ρ w e F f κ σ σN T := by
  have hi : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞ :=
    (densityKL_congr hp (ae_eq_refl _)).trans_ne h₀
  have ht := h.testing (hσ.trans_le hle) e.orthonormal hi h.nonneg h.mass
  have hsym (he : ExchangeableDensity (torusVolume d) p) : ExchangeableOn ρ T :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hx he t ht
  refine ⟨h,hp,hx,htr,hl,heq,?_,?_⟩
  · intro _ s hs
    have hu := h.finiteAt hi s hs
    exact ⟨hu,ht.nine hσ hle e.orthonormal hk hd hF hp hs hu⟩
  intro φ D M hφ s hs
  exact ht.ten hN hσ hle e.orthonormal hk hd hF hp hT.le hsym hφ hs
    (h.finiteAt hi s hs)

/-- Existence with the initial law prescribed up to volume-null sets.
No measurability assumption is needed beyond normalization. -/
theorem proposition1_of_multiplier (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Proposition1Solution p ρ w e F f κ σ σN T := by
  obtain ⟨ρ,w,h,hp,hx,htr,hl,heq⟩ := proposition1_closed_of_multiplier hN hT hσ hle e hk hd hF hb hn hm h₀
  exact ⟨ρ, w, h.proposition1 hN hT hσ hle e hk hd hF h₀ hp hx htr hl heq⟩

theorem proposition1 (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Proposition1Solution p ρ w e F f κ σ σN T :=
  proposition1_of_multiplier hN hT hσ hle e hk hd hF (FieldMultiplier.of_top e hb) hn hm h₀

end JabinWang
