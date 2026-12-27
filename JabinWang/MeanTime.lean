import JabinWang.CoverInterval
import JabinWang.ClosedChaos
import JabinWang.InitialChaos

/-!
# Root mean square marginal estimates on the closed interval
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {k : ℕ} {m : ℕ → ℕ} {C : ℝ}

noncomputable def intervalRMSError (k : ℕ) (u : ℝ → (Fin N → Cell d) → ℝ)
    (v : ℝ → Cell d → ℝ) (T : ℝ) : ℝ≥0∞ :=
  intervalCoverError (fun a : Fin k ↪ Fin N => a) u v T

noncomputable def essentialRMSError (k : ℕ) (u : ℝ → (Fin N → Cell d) → ℝ)
    (v : ℝ → Cell d → ℝ) (T : ℝ) : ℝ≥0∞ :=
  essentialCoverError (fun a : Fin k ↪ Fin N => a) u v T

namespace SelectedFamily

variable {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : SelectedFamily ρ q r v e F f κ T σ c τ Regular)
include h

theorem cover_bound {ι : Type*} [Fintype ι] {l : ℕ} {A : ι → Fin k ↪ Fin N}
    (hA : LabelCover A l) (hl : 0 < l) (hn : 0 < N) (hk : 0 < k) :
    intervalCoverError A (q N) v T ≤ (2 * k * intervalKL (q N) v T) ^ (1 / 2 : ℝ) := by
  obtain ⟨_,_,hw⟩ := (h.law N hn).equation
  refine iSup₂_le fun s hs => ?_
  have hu := hA.error_le hl hn hk (ae_of_all _ (hw.nonneg s)) (hw.mass s hs)
    hw.measurable.of_uncurry_left (h.pos hs) (h.measurable hs) (h.density s hs).2
  exact hu.trans (ENNReal.rpow_le_rpow
    (mul_le_mul_of_nonneg_left (particleKL_le_intervalKL hs) (zero_le _)) (by norm_num))

theorem rms_eq (hn : 0 < N) (hle : k ≤ N)
    (h0 : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞) :
    intervalRMSError k (q N) v T = essentialRMSError k (ρ N) r T := by
  haveI : Nonempty (Fin k ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  obtain ⟨_,hw,_⟩ := (h.law N hn).equation
  exact ((h.law N hn).traces h0).intervalCoverError_eq hw.toProbabilityData h.toReferenceVersion _

theorem rms_bound (hk : 0 < k) (hle : k ≤ N) :
    intervalRMSError k (q N) v T ≤ (2 * k * intervalKL (q N) v T) ^ (1 / 2 : ℝ) := by
  obtain ⟨_,hl,hA⟩ := ordered_cover hk hle
  exact h.cover_bound hA hl (hk.trans_le hle) hk

theorem rms_rate (hk : 0 < k) (hle : k ≤ N)
    (hC : 0 ≤ C) (hu : intervalKL (q N) v T ≤ ENNReal.ofReal (C / N)) :
    intervalRMSError k (q N) v T ≤ ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N) :=
  (h.rms_bound hk hle).trans ((ENNReal.rpow_le_rpow
    (mul_le_mul_of_nonneg_left hu (zero_le _)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
      (marginalError_rate_constant k N hC))

end SelectedFamily

end JabinWang
