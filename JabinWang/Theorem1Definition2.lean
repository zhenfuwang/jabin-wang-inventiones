import JabinWang.ReferenceVersion
import JabinWang.WeakDefinition2

/-!
# Theorem 1 from the weak entropy solution of Definition 2

The density assumptions on the supplied particle laws are up to null
sets. The gradient is specified by distributional testing in space and
time. Both equations use tests supported before the terminal time.
The selected representatives solve the equations with unchanged data,
and their estimate has exactly the original coefficient.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finiteness and the estimate for the raw laws almost everywhere,
and a pair of solutions obeying the bound on the closed interval.
The chosen particle solution has a terminal cluster law and is weakly
continuous on every shorter interval. -/
structure FirstOrder.Conclusion (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (t σ σN c : ℝ) (S : Set ℝ := Ici 1) : Prop where
  ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    EntropyAt (ρ s) (r s) (FirstOrder.upper ρ r κ f t σ σN c s)
  traces : ∃ v q, ReferenceVersion r v t c ∧ TorusReference v t c S ∧
    SpaceTimeFluxEquation κ F v e σ t ∧ InteriorEntropySolution q w e F f κ σN t ∧
    AEEntropyBound ρ v t (FirstOrder.upper ρ r κ f t σ σN c) ∧
    ClosedTraces ρ q v t (FirstOrder.upper ρ r κ f t σ σN c) ∧
    FirstOrder.upper q v κ f t σ σN c = FirstOrder.upper ρ r κ f t σ σN c

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E} {F : Cell d → E}
  {f : Cell d → ℝ} {κ : KernelDistribution d} {σ σN t c : ℝ} {S : Set ℝ}

theorem EntropyAt.congr {p p' : (Fin N → Cell d) → ℝ} {a a' : Cell d → ℝ} {b : ℝ}
    (h : EntropyAt p a b) (hp : p =ᵐ[Measure.pi (fun _ => torusVolume d)] p')
    (ha : a =ᵐ[volume] a') : EntropyAt p' a' b := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have he (i : Fin N) : ∀ᵐ x ∂m, a (x i) = a' (x i) :=
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae
      (show a =ᵐ[torusVolume d] a' from ae_restrict_of_ae ha)
  have hh : (fun x => p x * Real.log (p x / productDensity N a x)) =ᵐ[m]
      fun x => p' x * Real.log (p' x / productDensity N a' x) := by
    filter_upwards [hp, ae_all_iff.mpr he] with x hx hh
    simp only [productDensity, hx, hh]
  exact ⟨h.integrable.congr hh, (congrArg (· / (N : ℝ)) (integral_congr_ae hh.symm)).trans_le
    h.bound⟩

/-- The result uses only the exponent 2(d+1) from the supplied set. -/
theorem theorem1_definition2_of_exponent
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : WeakEntropySolution ρ w e F f κ σN t) :
    FirstOrder.Conclusion ρ r w e F f κ t σ σN c S := by
  obtain ⟨p, hversion, hparticle⟩ := (weakEntropySolution_iff ht.le e.orthonormal).mp hsol
  have h := hversion.symm.estimate (theorem1_interior_of_exponent hN ht hσ hσN hc e
    hκ hκ' hF hr hp heq hparticle)
  obtain ⟨v, q, hv, h0, ha, hb, hq⟩ := h.traces
  have hv' : ReferenceVersion r v t c := ⟨hv, h0, ha⟩
  have hr' := hv'.torus ht.le hr
  have heq' := (hv'.equation ht.le heq).spaceTime ht le_rfl hr' hp hκ hκ' e.orthonormal hF
  have hq' := hq.version hsol.measurable
  have hs := hsol.normalized ht.le e.orthonormal hq' hq.nonneg hq.mass
  refine ⟨?_, v, q, hv', hr', heq', hs, hb, hq, ?_⟩
  · filter_upwards [ha, hb] with s he hu
    exact hu.2.2.congr (ae_eq_refl _) he
  · rw [hv'.upper, hq'.upper]

/-- Theorem 1 with all the finite spatial exponents in the paper.
The regularity, weak equations and (8) refer only to the supplied laws. -/
theorem theorem1_definition2
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : WeakEntropySolution ρ w e F f κ σN t) :
    FirstOrder.Conclusion ρ r w e F f κ t σ σN c :=
  theorem1_definition2_of_exponent hN ht hσ hσN hc e hκ hκ' hF hr (referenceExponent_mem d)
    heq hsol

/-- The displayed inequality of Theorem 1, with the same explicit
coefficient in the exponent and the diffusivity error. -/
theorem FirstOrder.Conclusion.inequality (h : FirstOrder.Conclusion ρ r w e F f κ t σ σN c S) :
    let M := FirstOrder.coefficient ρ r f t σ σN c
    let k := kernelNorm κ
    let H₀ := particleEntropy (torusVolume d) (ρ 0) (r 0)
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤
      Real.exp (M * (k + k ^ 2) * s) * (H₀ + 1 / N + M * (1 + s * (1 + k ^ 2)) * |σ - σN|) :=
  h.ae.mono fun _ hs => hs.bound

end JabinWang
