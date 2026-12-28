import JabinWang.Theorem1Split
import JabinWang.Definition2Traces
import JabinWang.InviscidComparison
import JabinWang.CompactEntropy

/-!
# Extended relative entropy with a retained finite-particle shift
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder
variable {R A G J K : ℝ}

noncomputable def shiftedKLUpper (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (σ τ M s : ℝ) : ℝ≥0∞ :=
  let K := frobeniusKernelNorm κ
  ENNReal.ofReal (Real.exp (M * (K + K ^ 2) * s)) *
    (particleKL (torusVolume d) (ρ 0) (r 0) + 1 / N +
      ENNReal.ofReal (M * (1 + s * (1 + K ^ 2)) * |σ-τ|))

theorem shiftedKLUpper_infinite (h : particleKL (torusVolume d) (ρ 0) (r 0) = ∞) :
    shiftedKLUpper ρ r κ σ τ M s = ∞ := by
  dsimp only [shiftedKLUpper]
  rw [h,top_add,top_add,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']

theorem EndpointSolution.kl_eq (h : EndpointSolution ρ q w e F f κ τ T)
    (hT : 0 < T) (hv : ReferenceVersion r v T c)
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ))
    (hρ : JointTraceContinuous ρ T) (hs : s ∈ Icc 0 T) :
    particleKL (torusVolume d) (ρ s) (r s) = particleKL (torusVolume d) (q s) (v s) := by
  obtain ⟨_,htr⟩ := h.traces
  have he := htr.eq_of_jointConvergence hs
    (p := ρ s) fun φ hφ => (hρ φ hφ s hs).tendsto.mono_left (traceFilter_le _ _)
  rw [← hv.eq_of_continuous hT hr hv.agree hs, ← particleKL_congr he (ae_eq_refl (v s))]

/-- The time versions are chosen once, before choosing the diffusion
floor. If the prescribed traces are continuous the same estimate holds
at their actual values, including the terminal time. -/
def ShiftedKL (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σ τ T c : ℝ) (m : ℝ → ℝ) : Prop :=
  ∃ v q, ReferenceVersion r v T c ∧ ParticleVersion ρ q T ∧
    EntropySolution q e F f κ τ T ∧ (∀ s x, 0 ≤ q s x) ∧
    (∀ s ∈ Icc 0 T, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1) ∧
    (∀ β, 0 < β → β ≤ τ → ∀ s ∈ Icc 0 T,
      particleKL (torusVolume d) (q s) (v s) + 1/N ≤ shiftedKLUpper ρ r κ σ τ (m β) s) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) → JointTraceContinuous ρ T →
      ∀ s ∈ Icc 0 T, particleKL (torusVolume d) (ρ s) (r s) = particleKL (torusVolume d) (q s) (v s)
        ∨ particleKL (torusVolume d) (ρ 0) (r 0) = ∞)

variable {m : ℝ → ℝ}

theorem ShiftedKL.ae (h : ShiftedKL ρ r e F f κ σ τ T c m) (hβ : 0 < β) (hle : β ≤ τ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      particleKL (torusVolume d) (ρ s) (r s) + 1/N ≤ shiftedKLUpper ρ r κ σ τ (m β) s := by
  obtain ⟨v,q,hv,hq,_,_,_,hb,_⟩ := h
  filter_upwards [hq.agree,hv.agree,ae_restrict_mem measurableSet_Icc] with s hx hy hs
  rw [particleKL_congr hx (ae_restrict_of_ae hy.symm)]
  exact hb β hβ hle s hs

theorem ShiftedKL.continuous (h : ShiftedKL ρ r e F f κ σ τ T c m)
    (hβ : 0 < β) (hle : β ≤ τ) (hr : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ))
    (hρ : JointTraceContinuous ρ T) (hs : s ∈ Icc 0 T) :
    particleKL (torusVolume d) (ρ s) (r s) + 1/N ≤ shiftedKLUpper ρ r κ σ τ (m β) s := by
  obtain ⟨v,q,_,_,_,_,_,hb,he⟩ := h
  rcases he hr hρ s hs with h' | h'
  · rw [h']
    exact hb β hβ hle s hs
  rw [shiftedKLUpper_infinite h']
  exact le_top
end JabinWang
