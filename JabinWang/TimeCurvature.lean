import JabinWang.InteractionNorms
import JabinWang.HessianSize

/-!
# Uniform spatial moment bounds with exponent-dependent exceptional sets
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A C J : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

open Set (Icc)
variable {v p : ℝ → Cell d → ℝ} {F : Cell d → E} {σ τ R H : ℝ}

/-- The supremum in Section 2.6 first takes the essential bound in
time for one exponent. Its null set may depend on that exponent. -/
noncomputable def timeLpRate (v : ℝ → Cell d → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ⨆ a : Set.Ici (1 : ℝ),
    essSup (fun s => eLpNorm (v s) (ENNReal.ofReal a.val) (torusVolume d))
      (volume.restrict (Icc 0 T)) / ENNReal.ofReal a.val

theorem timeLpRate_le_iff :
    timeLpRate v T ≤ ENNReal.ofReal A ↔
      ∀ a : ℝ, 1 ≤ a → ∀ᵐ s ∂volume.restrict (Icc 0 T),
        eLpNorm (v s) (ENNReal.ofReal a) (torusVolume d) ≤ ENNReal.ofReal (a * A) := by
  unfold timeLpRate
  simp only [iSup_le_iff,Subtype.forall,Set.mem_Ici]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have ht := zero_lt_one.trans_le ha
  rw [ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul ht.le]
  exact ⟨fun h => (ENNReal.ae_le_essSup _).mono fun _ hs => hs.trans h,
    fun h => essSup_le_of_ae_le _ h⟩

theorem timeLpRate_growth (hm : ∀ s, Measurable (v s)) (h : timeLpRate v T ≠ ⊤) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      LpGrowth (torusVolume d) (v s) (timeLpRate v T).toReal := by
  have hb := timeLpRate_le_iff.mp (ENNReal.ofReal_toReal h).symm.le
  have hn (n : ℕ) : ∀ᵐ s ∂volume.restrict (Icc 0 T), 1 ≤ n →
      eLpNorm (v s) n (torusVolume d) ≤ ENNReal.ofReal (n * (timeLpRate v T).toReal) := by
    by_cases hl : 1 ≤ n
    · simpa only [hl,forall_const,ENNReal.ofReal_natCast] using hb n (by exact_mod_cast hl)
    · simp [hl]
  filter_upwards [ae_all_iff.mpr hn] with s hs
  intro n hl
  refine ⟨⟨(hm s).aestronglyMeasurable,(hs n hl).trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs n hl)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

noncomputable def curvatureRate (v : ℝ → Cell d → ℝ) (T : ℝ) : ℝ≥0∞ :=
  timeLpRate (fun s => hessianLength (canonicalHess v s)) T

theorem curvatureRate_growth (hm : Measurable (Function.uncurry v))
    (h : curvatureRate v T ≠ ⊤) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      LpGrowth (torusVolume d) (hessianLength (canonicalHess v s))
        (curvatureRate v T).toReal := by
  refine timeLpRate_growth ?_ h
  intro s
  unfold hessianLength
  apply Measurable.sqrt
  exact Finset.measurable_sum _ fun k _ =>
    ((canonicalHess_measurable hm k).comp measurable_prodMk_left).pow_const _
end JabinWang
