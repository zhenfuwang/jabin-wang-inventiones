import JabinWang.Proposition1Approximation

/-!
# Theorem 1 from initial data at strong critical integrability
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ} {G : ℕ → Cell d → E}

/-- A choice of both witnesses made before the comparison data are given.
This includes the original relative entropy bound, the quadratic estimate
and the entropy and marginal identities for every regular reference. -/
structure Theorem1Solution (p : (Fin N → Cell d) → ℝ)
    (ρ : ℝ → (Fin N → Cell d) → ℝ) (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (σ σN T : ℝ) : Prop extends Proposition1Solution p ρ w e F f κ σ σN T where
  current : ParticleCurrent ρ F T
  references : ∀ {r : ℝ → Cell d → ℝ} {P : Set ℝ} {ν c : ℝ}, 0 < ν → 0 < c →
    TorusReference r T c P → referenceExponent d ∈ P → CompactFluxEquation κ F r e ν T →
    (∃ v, ReferenceVersion r v T c ∧ TorusReference v T c P ∧ SpaceTimeFluxEquation κ F v e ν T) ∧
    ∀ v, ReferenceVersion r v T c → ReferenceEstimates ρ ρ r v κ f T ν σN c

theorem Proposition1Solution.theorem1 (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
    (h : Proposition1Solution p ρ w e F f κ σ σN T) (hi : ParticleCurrent ρ F T) :
    Theorem1Solution p ρ w e F f κ σ σN T := by
  obtain ⟨_,ht⟩ := h.traces
  refine ⟨h,hi,?_⟩
  intro r P ν c hν hc hr hp heq
  obtain ⟨v,hv⟩ := theorem1_quadratic_uniform hT hc e hk hd hF hr hp heq
  exact ⟨⟨v,hv.toReferenceVersion,hv.regularity,hv.equation⟩,
    fun _ => ht.reference_estimates hN hT (hσ.trans_le hle) hν hc e hk hd hF
      ⟨w,h.toCompactEntropySolution⟩ hr hp heq⟩

theorem proposition1_of_form (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hdim : 1 < d) (ha : FieldApproximable F e)
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Proposition1Solution p ρ w e F f κ σ σN T ∧ ParticleCurrent ρ F T := by
  obtain ⟨G,hG⟩ := ha.approximation hdim e.orthonormal hF
  exact proposition1_of_approximation hN hT hσ hle e hk hd hF hG hn hm h₀

theorem theorem1_from_initial_of_form (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hdim : 1 < d) (ha : FieldApproximable F e)
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Theorem1Solution p ρ w e F f κ σ σN T := by
  obtain ⟨ρ,w,h,hi⟩ := proposition1_of_form hN hT hσ hle e hk hd hF hdim ha hn hm h₀
  exact ⟨ρ,w,h.theorem1 hN hT hσ hle e hk hd hF hi⟩

/-- The endpoint r = d / 2 is included for d > 2. All r > 1 are
allowed on the two-dimensional torus. There is no structural restriction
on the directions of the field or the interaction. -/
theorem theorem1_from_initial_of_memLp (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hdim : 1 < d) {r : ℝ} (hr : 1 < r) (hle' : (d:ℝ) / 2 ≤ r)
    (hi : MemLp F (ENNReal.ofReal r) (torusVolume d))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Theorem1Solution p ρ w e F f κ σ σN T :=
  theorem1_from_initial_of_form hN hT hσ hle e hk hd hF hdim
    (FieldApproximable.of_memLp hF hdim hr hle' hi) hn hm h₀

theorem theorem1_from_initial_critical (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hdim : 2 < d) (hi : MemLp F (ENNReal.ofReal ((d:ℝ) / 2)) (torusVolume d))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Theorem1Solution p ρ w e F f κ σ σN T := by
  have hd' : (2:ℝ) < d := by exact_mod_cast hdim
  exact theorem1_from_initial_of_memLp hN hT hσ hle e hk hd hF (by omega)
    (by linarith) le_rfl hi hn hm h₀

end JabinWang
