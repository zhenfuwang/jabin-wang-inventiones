import JabinWang.KernelSplitDivergence
import JabinWang.ShiftedRate
import JabinWang.ExistenceSystem

/-!
# An explicit moment coefficient independent of the solenoidal drifts
-/

namespace JabinWang

open MeasureTheory Filter Set Finset Existence
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {T σ B : ℝ} {κ : KernelDistribution d}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}
  {G : ℕ → Cell d → E}

/-- A particle sees at most N - 1 nonzero terms, with normalization N. -/
def rowCeiling (N : ℕ) (B : ℝ) : ℝ := ((N - 1 : ℕ) : ℝ) * B / N

theorem particleRow_ceiling {k : Cell d → ℝ} (hb : ∀ x, |k x| ≤ B) (hz : k 0 = 0)
    (i : Fin N) (z : SpaceTime N d) : |particleRow k i z| ≤ rowCeiling N B := by
  rw [particleRow,empiricalRowMean,← sum_erase_add _ (fun l => k (z.2 i - z.2 l))
    (mem_univ i),sub_self,hz,add_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),rowCeiling]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  exact (sum_le_sum fun j _ => hb _).trans_eq (by
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin])

/-- The divergence bound and the negative norm of the divergence of the
kernel suffice, including the case of a single particle. -/
def currentEnvelope (N : ℕ) (κ : KernelDistribution d) (f : Cell d → ℝ) (σ : ℝ) : ℝ :=
  N * divergenceSize f + (N * (d:ℝ)) *
    (rowCeiling N (2 * negativeNorm (kernelDiv κ)) ^ 2 / (2 * σ))

def currentCoefficient (N : ℕ) (κ : KernelDistribution d) (f : Cell d → ℝ) (σ T : ℝ) : ℝ :=
  shiftFactor (currentEnvelope N κ f σ) T σ

theorem currentCoefficient_pos (N : ℕ) (κ : KernelDistribution d) (f : Cell d → ℝ)
    (hσ : 0 < σ) (T : ℝ) : 0 < currentCoefficient N κ f σ T :=
  shiftFactor_pos _ _ hσ

theorem Existence.System.current_envelope (L : System d E)
    (hb : ∀ j x, |L.U j x| ≤ 2 * negativeNorm (kernelDiv L.κ)) (N : ℕ) (T : ℝ) :
    (L.production N T).Envelope (currentEnvelope N L.κ L.f L.σ) := by
  have hd : 0 ≤ divergenceSize L.f := ENNReal.toReal_nonneg
  have hσ := L.positive
  refine ⟨by unfold currentEnvelope; positivity,?_⟩
  have hf : ∀ᵐ z ∂region N d T, ∀ i : Fin N, |L.f (z.2 i)| ≤ divergenceSize L.f := by
    refine ae_all_iff.mpr fun i => ?_
    have hp : ∀ᵐ x ∂torusVolume d, |L.f x| ≤ divergenceSize L.f :=
      ae_restrict_of_ae L.divergence.distributional.div_bound
    have hq := (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae hp
    exact Measure.quasiMeasurePreserving_snd.ae hq
  filter_upwards [hf] with z hz
  unfold currentEnvelope
  refine add_le_add ?_ ?_
  · change |∑ i : Fin N, L.f (z.2 i)| ≤ _
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hz i).trans_eq (by simp))
  have ha (k : Axis N d) : (L.production N T).U k z ^ 2 / (2 * L.σ) ≤
      rowCeiling N (2 * negativeNorm (kernelDiv L.κ)) ^ 2 / (2 * L.σ) :=
    div_le_div_of_nonneg_right
      (sq_le_sq' (neg_le_of_abs_le (particleRow_ceiling (hb k.2)
        (L.split.vector_zero k.2) k.1 z)) (le_of_abs_le (particleRow_ceiling (hb k.2)
        (L.split.vector_zero k.2) k.1 z))) (by positivity)
  exact (sum_le_sum fun k _ => ha k).trans_eq (by simp [Axis])

end

end JabinWang
