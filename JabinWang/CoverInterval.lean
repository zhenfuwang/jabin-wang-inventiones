import JabinWang.CoverTrace

/-!
# Suprema over time for finite collections of marginals
-/

namespace JabinWang
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] {N k d : ℕ}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {p : (Fin N → Cell d) → ℝ}
  {r v : ℝ → Cell d → ℝ} {s T c : ℝ} {B : ℝ → ℝ}

/-- The time supremum is outside the average over labels. -/
noncomputable def intervalCoverError (A : ι → Fin k ↪ Fin N)
    (q : ℝ → (Fin N → Cell d) → ℝ) (v : ℝ → Cell d → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ⨆ s ∈ Icc 0 T, coverError (torusVolume d) A (q s) (v s)

noncomputable def essentialCoverError (A : ι → Fin k ↪ Fin N)
    (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ) (T : ℝ) : ℝ≥0∞ :=
  essSup (fun s => coverError (torusVolume d) A (ρ s) (r s)) (volume.restrict (Icc 0 T))

theorem EssentialCluster.cover_le (h : EssentialCluster ρ p T s) (hs : s ∈ Icc 0 T)
    (hp : ProbabilityData ρ T) (hv : ReferenceVersion r v T c)
    (hm : Measurable p) (hn : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    [Nonempty ι] (A : ι → Fin k ↪ Fin N) :
    coverError (torusVolume d) A p (v s) ≤ essentialCoverError A ρ r T := by
  obtain ⟨l,hl,hle,hlim⟩ := h
  choose g hg hb using fun i => marginal_cluster_test hle hlim hs hp hv hm hn (A i)
  have ht := tendsto_finset_sum univ fun i _ => ENNReal.Tendsto.pow (n := 2) (hg i)
  have hC : (Fintype.card ι : ℝ≥0∞) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  refine le_of_tendsto ((ENNReal.Tendsto.div_const ht (Or.inr hC)).ennrpow_const (1 / 2 : ℝ)) ?_
  have hu : ∀ᶠ u in l, coverError (torusVolume d) A (ρ u) (r u) ≤ essentialCoverError A ρ r T :=
    (ENNReal.ae_le_essSup (μ := volume.restrict (Icc 0 T))
      (fun u => coverError (torusVolume d) A (ρ u) (r u))).filter_mono (hle.trans inf_le_right)
  filter_upwards [hu,eventually_all.mpr hb] with u hu' hu''
  exact le_trans (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right
    (sum_le_sum fun i _ => pow_le_pow_left₀ (zero_le _) (hu'' i) 2) _) (by norm_num)) hu'

theorem ClosedTraces.intervalCoverError_eq (h : ClosedTraces ρ q v T B)
    (hp : ProbabilityData ρ T) (hv : ReferenceVersion r v T c)
    [Nonempty ι] (A : ι → Fin k ↪ Fin N) :
    intervalCoverError A q v T = essentialCoverError A ρ r T := by
  refine le_antisymm (iSup₂_le fun s hs => (h.essential hs).cover_le hs hp hv
    h.measurable.of_uncurry_left (h.mass s hs) A) ?_
  apply essSup_le_of_ae_le
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.agree,hv.agree] with s hs he he'
  refine le_iSup₂_of_le s hs ?_
  have hr : r s =ᵐ[torusVolume d] v s := ae_restrict_of_ae he'.symm
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine ENNReal.div_le_div_right (sum_le_sum fun i _ => ?_) _
  exact le_of_eq (congrArg (· ^ 2) (eLpNorm_congr_ae
    ((marginalDensity_congr (A i) he.symm).sub (productDensity_congr k hr))))

end JabinWang
