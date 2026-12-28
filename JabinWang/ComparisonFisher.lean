import JabinWang.ComparisonScore
import JabinWang.FisherEstimate
import JabinWang.SelfTraces

/-!
# The first-order Fisher estimate for the original density versions
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open SingularFlow

open FirstOrder

variable {T : ℝ}

/-- The relative information is retained after spending θ/2 on the
interaction. The remaining parameters control the viscosity error. -/
structure Estimate (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (r v : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (T σ τ c : ℝ) : Prop where
  energy : RelativeFisherData ρ w e r T
  defect : EntropyDefect (entropyDefect q w f κ τ) T
  bound : ∀ θ ξ η, 0 < θ → Damping σ τ ξ η → θ / 2 ≤ ξ → ∀ s ∈ Icc 0 T,
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N +
      (ξ - θ / 2) * fisherIntegral ρ w e r s ≤
        shiftedUpper N (particleEntropy (torusVolume d) (ρ 0) (r 0))
          (quadraticGrowth κ θ c (FirstOrder.size r T)) (η * (d * (FirstOrder.size r T / c)) ^ 2) s

theorem Estimate.fisher (h : Estimate ρ q w e r v κ f T σ τ c) (hτ : 0 < τ) :
    FisherEstimate ρ q w e r v κ f T σ τ c := by
  refine ⟨h.energy, h.defect, fun θ hθ hle => ?_⟩
  exact h.bound θ _ _ hθ (quadratic σ hτ)
    ((div_le_div_of_nonneg_right hle (by norm_num : (0:ℝ) ≤ 2)).trans
      (half_le_diffusionWeight σ hτ.le))

/-- Restore the original score and entropy data after deriving an
estimate against a global representative of the reference. -/
theorem Terminal.estimate {Y : ℝ → ℝ} (hd' : Terminal q w f κ τ T)
    (hT : 0 < T) (he : Orthonormal ℝ e) (hversion : ParticleVersion ρ q T)
    (hq : ClosedTraces ρ q (fun _ _ => 1) T Y)
    (hc : 0 < c) (hr : W1Reference r T c B C) (hv : ReferenceVersion r v T c)
    (hz : SelectedDensity r p T c B G) (hC : 0 ≤ G)
    (hbound : ∀ θ ξ η, 0 < θ → Damping σ τ ξ η → θ / 2 ≤ ξ →
      let H := curve q (entropyCeiling q w f κ τ) (Function.curry p)
      ∀ s ∈ Icc 0 T, H s + retained q w e p (spatialGradient p) ξ θ s ≤
        shiftedUpper N (H 0) (quadraticGrowth κ θ c (FirstOrder.size r T))
          (η * (d * (FirstOrder.size r T / c)) ^ 2) s) :
    Estimate ρ q w e r v κ f T σ τ c := by
  have hu := hz.reference hc
  refine ⟨hd'.fisher hversion hT.le hq.nonneg hz hC hc hr.measurable he,hd'.defect,?_⟩
  intro θ ξ η hθ hξ hle s hs
  have hb := hbound θ ξ η hθ hξ hle s hs
  have hi := left_mem_Icc.mpr hT.le
  rw [curve_eq (hq.reference_endpoint hu.toTraceReference hs),
    curve_eq (hq.reference_endpoint hu.toTraceReference hi), hd'.defect.initial, zero_div,
    add_zero, retained_eq hz hC hr.measurable q w hs e] at hb
  rw [hv.unique hu hT hs, hversion.fisher_integral hs.2,
    particleEntropy_congr_law _ hversion.initial,
    ← particleEntropy_congr_reference (q 0) hu.initial]
  exact hb

/-- The same upper bound as in the second-order theorem. The
continuous density is needed only on the left side at a given time.
Both scores in the integrated term use the original inputs. -/
theorem estimate (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hv : ReferenceVersion r v T c) :
    Estimate ρ q w e r v κ f T σ τ c := by
  obtain ⟨p, hp, _⟩ := SingularFlow.select hr hT e.orthonormal hF hk heq
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  obtain ⟨z, hz, hg⟩ := extend hr hp hC hT
  have he := SingularFlow.transfer hT.le hz heq
  have hd' := terminal hN hT hτ e hk hd hF h0 h
  obtain ⟨_,hq⟩ := h.traces
  exact hd'.estimate hT e.orthonormal h.version hq hc hr hv hz hC fun _ _ _ hθ hξ hle =>
    endpoint hN hT hτ e hk hd hF h0 h hz hc hC hg (firstOrderSize_nonneg _ _ _) he hθ hξ hle

end RoughReference

end JabinWang
