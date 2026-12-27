import JabinWang.Theorem2Weighted

/-!
# Remark 6 at equal diffusivities, including zero

The exponential coefficient here uses the dimension, the density
upper bound and the two weighted growth constants. For a bounded
velocity only the dimension and weighted score growth are needed.
The density gradient, the divergence bound on the external field and
the length of the interval do not enter the coefficient.
-/

namespace JabinWang
open MeasureTheory Real Set Inviscid
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {A B C G M L R σ t : ℝ}

def Inviscid.EqualEstimate (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (M R t : ℝ) : Prop :=
  let H q := particleKL (torusVolume d) (ρ q) (r q)
  ∀ᵐ s ∂volume.restrict (Icc 0 t),
    H s + 1 / N ≤ ENNReal.ofReal (exp (M * R * s)) * (H 0 + 1 / N)

theorem Inviscid.Estimate.cancel (h : Estimate ρ r M R σ σ G t) : EqualEstimate ρ r M R t := by
  simpa [Estimate, EqualEstimate, mismatch] using h

theorem Inviscid.EqualEstimate.linear (h : EqualEstimate ρ r M R t) (σ : ℝ) :
    LinearEstimate ρ r M R σ σ t := by
  unfold LinearEstimate
  dsimp only
  filter_upwards [h] with s hs
  apply le_trans (le_add_right (c := 1 / (N : ℝ≥0∞)) le_rfl)
  simpa using hs

theorem remark6_bounded (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hG : 0 ≤ G)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hv : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G) :
    ∀ N : ℕ, 0 < N → ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A σ t →
      EqualEstimate ρ r (coefficient d G) (A + L) t := by
  have hu := hr.weighted e hd ht hG hF hk heq hg
  intro N hN ρ w hw
  exact (theorem2_bounded_quadratic e hd ht (densityFloor_pos d G) hG hF hk hv hu heq hg
    N hN σ hσ id ρ w hw).cancel

theorem remark6 (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∀ N : ℕ, 0 < N → ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A σ t →
      EqualEstimate ρ r (weightedCoefficient d B G M) (A + L) t := by
  intro N hN ρ w hw
  exact (theorem2_quadratic e hd ht hG hM hF hk hr heq hg hs N hN σ hσ id ρ w hw).cancel

end JabinWang
