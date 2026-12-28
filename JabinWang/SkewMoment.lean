import JabinWang.SkewShiftTrial
import JabinWang.MomentBalanceLimit

/-!
# Uniform moments for systems with different skew potentials
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

variable {K δ : ℝ}

namespace Potential

variable (A : Potential d) (L : System d E) (P : Initial N d)

theorem moment_balance (hT : 0 ≤ T) (hK : (L.production N T).Envelope K) :
    MomentBalance (T := T) L P (A.residual L P) K :=
  ⟨A.conditional_balance L P hT, A.residual_time L P,
    fun W => A.shifted_feasible L P W hT hK⟩

/-- The approximating systems can vary both parts of the drift. Only
the entropy production must be shared, including the diffusion. -/
theorem moment_cluster {ι : Type*} (B : ι → Potential d) (U : Ultrafilter ι)
    (hT : 0 ≤ T) (G : ι → System d E)
    (he : ∀ i, (G i).production N T = L.production N T)
    (hK : (L.production N T).Envelope K) :
    ∃ (q : ι → Population N d T) (v : Population N d T),
      (∀ i, Evolution (B i) (G i) P T (q i)) ∧
      (∀ i, MomentControl P (shiftFactor K T L.σ) (q i)) ∧
      L.Estimates P T v ∧
      (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn (density P v) T) ∧
      PopulationLimit U q v ∧ GradientPairing U q ∧
      (∀ i, ExchangeableDensity (torusVolume d) P.p → ExchangeableOn (density P (q i)) T) := by
  have hk (i) : ((G i).production N T).Envelope K := by rw [he]; exact hK
  obtain ⟨q,v,hq,ha⟩ := MomentBalance.cluster L P U hT G he
    (fun i => (B i).moment_balance (G i) P hT (hk i))
  exact ⟨q,v,fun i => ⟨(hq i).1,(hq i).2⟩,ha⟩

end Potential

end Skew

end

end JabinWang
