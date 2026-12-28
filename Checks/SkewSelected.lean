import Checks.SkewReference
import Checks.EndpointLabels
import JabinWang.SkewClosed

/-!
# Correcting a biased terminal slice with two singular drifts
-/

namespace JabinWang

namespace Checks.SkewStrip

open MeasureTheory Filter Set Inviscid Skew StripCollision
open scoped ENNReal RealInnerProductSpace

noncomputable section

theorem particles {N : ℕ} {T τ : ℝ} (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ) :
    Skew.Solution (N := N) strip (fun _ _ => 1) 0 shearBasis (shearField singularProfile)
      0 lineKernel τ T :=
  flat_iff.mpr (lineKernel_theorem1 hN hT hτ).2.2.1.toCompactEntropySolution

theorem selected {N : ℕ} {T : ℝ} (hN : 0 < N) (hT : 0 < T) :
    let p := TerminalLabels.flow T N
    let F := shearField singularProfile
    Skew.Solution strip p 0 shearBasis F 0 lineKernel 1 T ∧
    (¬ EquationAt strip p 0 shearBasis F lineKernel 1 T) ∧
    ∃ q, Selected strip p q 0 shearBasis F 0 lineKernel 1 T ∧ JointLimit p q T ∧
      ∀ s ∈ Icc 0 T, (q s =ᵐ[Existence.base N 2] fun _ => 1) ∧
        EquationAt strip q 0 shearBasis F lineKernel 1 s ∧
        ExtendedDissipation (E := EuclideanSpace ℝ (Fin 2)) q 0 0 lineKernel 1 s := by
  intro p F
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hv := (TerminalLabels.version hT hN).1
  have h := (particles hN hT zero_lt_one).congr hv
  have hi : absoluteKL (Existence.base N 2) (p 0) ≠ ⊤ :=
    hv.initial_absolute.symm.trans_ne (by simp [absoluteKL,densityKL])
  have hF := (singularShear_current N).1
  have hd := lineKernel_solenoidal.div_mem
  have hk := kernelSplit_chosen lineKernel_mem hd
  obtain ⟨q,hq⟩ := h.selection hN hT zero_lt_one e lineKernel_mem hd hF hi
  obtain ⟨hj,he⟩ := hq.closed_of_absolute hT e hk hF TerminalLabels.shear_potential
  refine ⟨h,fun heq => (TerminalLabels.endpoint_labels hT hN).2.2.2
    (flat_equationAt_iff.mp heq),q,hq,hj,fun s hs => ⟨?_,he s hs,?_⟩⟩
  · obtain ⟨_,htr⟩ := hq.traces
    exact htr.eq_of_limit hs measurable_const (fun _ => zero_le_one) (by simp)
      (fun ψ _ => tendsto_const_nhds.congr' (hv.pairing s ψ))
  · exact hq.dissipation zero_lt_one e.orthonormal hk hF hs

end

end Checks.SkewStrip

end JabinWang
