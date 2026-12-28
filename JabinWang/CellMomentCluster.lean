import JabinWang.WeakMomentBall
import JabinWang.TorusRegularity
import JabinWang.SkewPotential
import JabinWang.TestGradient

/-!
# A periodic weak limit retaining a second prescribed moment bound
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace SobolevTrace

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

/-- A single choice of filter works for all coordinates and all spatial
tests. The two bounds have independent constants. Only the L² bound is
used to produce the cluster point. -/
theorem cluster (U : Ultrafilter ℕ) {f : ℕ → Cell d → ℝ}
    (hp : 1 ≤ p) (hM : 0 ≤ M) (hf : ∀ n, CellLpAt (f n) p M)
    (h₂ : ∀ n, CellLpAt (f n) 2 L) :
    ∃ g, CellLpAt g p M ∧ ∀ ψ, PeriodicTest ψ →
      Tendsto (fun n => ∫ x, f n x * ψ x ∂torusVolume d) (U : Filter ℕ)
        (𝓝 (∫ x, g x * ψ x ∂torusVolume d)) := by
  let m := torusVolume d
  let F : ℕ → Lp ℝ 2 m := fun n => (h₂ n).mem.toLp (f n)
  have he (n) : F n =ᵐ[m] f n := (h₂ n).mem.coeFn_toLp
  have hb (n) : ‖F n‖ ≤ L := by
    rw [show F n = (h₂ n).mem.toLp (f n) from rfl, Lp.norm_toLp]
    exact (h₂ n).bound
  obtain ⟨G, hG⟩ := hilbert_cluster U hb
  have hnorm : eLpNorm G p m ≤ ENNReal.ofReal M := by
    refine weak_bound hp (f := F) (fun n => ?_) hG
    rw [eLpNorm_congr_ae (he n), ENNReal.le_ofReal_iff_toReal_le (hf n).mem.eLpNorm_ne_top hM]
    exact (hf n).bound
  obtain ⟨g, hm, hper, hg⟩ := cell_periodic_version (Lp.memLp G).aemeasurable
  have hgb : eLpNorm g p m ≤ ENNReal.ofReal M := (eLpNorm_congr_ae hg).trans_le hnorm
  refine ⟨g, ⟨hm, hper, ⟨hm.aestronglyMeasurable, hgb.trans_lt ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_le_of_le_ofReal hM hgb⟩, fun ψ hψ => ?_⟩
  let Ψ : Lp ℝ 2 m := (hψ.memLp 2).toLp ψ
  have heq (A : Lp ℝ 2 m) {a : Cell d → ℝ} (ha : A =ᵐ[m] a) :
      ⟪A, Ψ⟫ = ∫ x, a x * ψ x ∂m := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha, (show Ψ =ᵐ[m] ψ from (hψ.memLp 2).coeFn_toLp)] with x hx hy
    simp [hx, hy, mul_comm]
  simpa only [fun i => heq _ (he i), heq _ hg.symm] using hG Ψ

end SobolevTrace

end JabinWang
