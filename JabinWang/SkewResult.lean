import JabinWang.SkewUniform
import JabinWang.Theorem1W1

/-!
# The comparison estimate on the full interval for skew solutions
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ}
  {K θ ξ β : ℝ}

variable {l : ℝ × Cell d → ℝ}

open RoughReference FirstOrder
variable {M L ξ₀ C₀ R₀ : ℝ}

open SingularFlow

def EntropySolution (A : Potential d) (ρ : ℝ → Config N d → ℝ) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d) (τ T : ℝ) : Prop :=
  ∃ w, Solution A ρ w e F f κ τ T

theorem zero_entropy_iff :
    EntropySolution 0 ρ e F f κ τ T ↔ JabinWang.EntropySolution ρ e F f κ τ T :=
  exists_congr fun _ => zero_solution_iff

/-- One pair of selected laws realizes the linear and quadratic bounds,
including the original coefficient and the full relative information. -/
structure Comparison (A : Potential d) (ρ q : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (r v : ℝ → Cell d → ℝ) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d) (T σ τ c : ℝ) : Prop where
  reference : ReferenceVersion r v T c
  regularity : ∃ B C, W1Reference v T c B C ∧ SelectedDensity r (Function.uncurry v) T c B C
  equation : ReferenceEquation A κ F v e σ T
  full : FullReference A κ F v e σ T
  version : ParticleVersion ρ q T
  original : Solution A ρ w e F f κ τ T
  solution : ClosedSolution A q w e F f κ τ T
  invariant : extendedUpper q v κ f T σ τ c = extendedUpper ρ r κ f T σ τ c
  quadratic : QuadraticEstimate ρ q r v κ T σ τ c
  uniform : UniformEstimate ρ q r v κ f T σ τ c
  upper : ∀ s ∈ Icc 0 T, particleKL (torusVolume d) (q s) (v s) ≤
    extendedUpper ρ r κ f T σ τ c s
  finite : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ⊤ →
    Selected A ρ q w e F f κ τ T ∧ StrongTraceAt ρ q T 0 (ρ 0) ∧
      Conclusions ρ q w e r v κ f T σ τ c

theorem Uniform.compare (h : Uniform A r v e F f κ T σ c B C)
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ) (hc : 0 < c)
    (hr : W1Reference r T c B C) (hw : Solution A ρ w e F f κ τ T) :
    ∃ q, Comparison A ρ q w r v e F f κ T σ τ c := by
  obtain ⟨q,hq,hcl,hb,hu⟩ := h.estimate hN (hσ.trans_le hle) hw
  have hk (s) (hs : s ∈ Icc 0 T) : particleKL (torusVolume d) (q s) (v s) ≤
      extendedUpper ρ r κ f T σ τ c s := by
    by_cases hi : particleKL (torusVolume d) (ρ 0) (r 0) = ⊤
    · rw [extendedUpper_infinite hi]
      exact le_top
    exact (((hu hi).2.2.initial hσ).original hle).2 s hs
  exact ⟨q,h.toReferenceVersion,⟨_,_,h.regularity,h.selected⟩,h.equation,h.full,hq,hw,hcl,
    extendedUpper_congr h.toReferenceVersion hq,hb,
    uniformEstimate_of_bound h.toReferenceVersion hT hN hσ hc hw.toProbabilityData
      (intrinsic hr) hk,hk,hu⟩

theorem Comparison.inequality (h : Comparison A ρ q w r v e F f κ T σ τ c) :
    let M := coefficient ρ r f T σ τ c
    let k := kernelNorm κ
    let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
    ∀ᵐ s ∂volume.restrict (Icc 0 T), particleKL (torusVolume d) (ρ s) (r s) ≤
      ENNReal.ofReal (Real.exp (M * (k + k ^ 2) * s)) *
        (H₀ + 1 / N + ENNReal.ofReal (M * (1 + s * (1 + k ^ 2)) * |σ - τ|)) := by
  filter_upwards [h.reference.agree,h.version.agree,ae_restrict_mem measurableSet_Icc]
    with s he he' hs
  rw [particleKL_congr he' (show r s =ᵐ[torusVolume d] v s from ae_restrict_of_ae he.symm)]
  exact h.upper s hs

theorem Comparison.continuous (h : Comparison A ρ q w r v e F f κ T σ τ c)
    (hT : 0 < T) (hτ : 0 < τ) (hr : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ Set.univ))
    (hρ : JointTraceContinuous ρ T) :
    QuadraticEstimate ρ ρ r r κ T σ τ c ∧
    ∀ s ∈ Icc 0 T, particleKL (torusVolume d) (ρ s) (r s) ≤
      extendedUpper ρ r κ f T σ τ c s := by
  have he (hi : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ⊤) (s) (hs : s ∈ Icc 0 T) :
      particleKL (torusVolume d) (ρ s) (r s) = particleKL (torusVolume d) (q s) (v s) := by
    have ht := (h.finite hi).2.2.shifted τ hτ le_rfl
    have hq := ht.eq_of_jointConvergence hs (p := ρ s)
      fun φ hφ => (hρ φ hφ s hs).tendsto.mono_left (traceFilter_le _ _)
    rw [← h.reference.eq_of_continuous hT hr h.reference.agree hs,
      particleKL_congr hq (ae_eq_refl (v s))]
  constructor
  · unfold QuadraticEstimate
    intro G L H₀ θ hθ hle s hs
    by_cases hi : H₀ = ⊤
    · rw [hi,top_add,top_add,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
      exact le_top
    rw [he hi s hs]
    exact h.quadratic θ hθ hle s hs
  intro s hs
  by_cases hi : particleKL (torusVolume d) (ρ 0) (r 0) = ⊤
  · rw [extendedUpper_infinite hi]
    exact le_top
  rw [he hi s hs]
  exact h.upper s hs

end Skew

end

end JabinWang
