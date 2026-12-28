import Checks.LineCurvature
import JabinWang.SmoothCurvature

/-!
# Two applications of Lemma 3 with a singular force
-/

namespace JabinWang
open MeasureTheory Filter Set Real FirstOrder
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.Compression
noncomputable section


open Jump Waves

theorem estimate {β : ℝ} (hβ : 0 < β) :
    1 / 4 ≤ β / 4 * sliceFisher particles (jointLogGradient joint shearBasis)
        shearBasis (fun _ => 1) 0 0 +
      32 * exp 1 ^ 2 * k *
        (particleEntropy (torusVolume 2) joint (fun _ => 1) + 1/2) := by
  have hr : PeriodicTest (fun _ : Cell 2 => 1) := ⟨contDiff_const,fun _ _ => rfl⟩
  have hz : (fun j => cellPartial j (fun _ : Cell 2 => (1:ℝ))) = 0 := by
    funext j x
    simp [cellPartial]
  have hh (x) : hessianLength (cellHessian (fun _ : Cell 2 => 1)) x ≤ 0 := by
    have he (j) : cellPartial j (fun _ : Cell 2 => (1:ℝ)) = 0 := congrFun hz j
    simp [hessianLength,cellHessian,he,cellPartial]
  have h := lemma3_smooth (by decide) hβ shearBasis_orthonormal probability hr
    one_pos (fun _ => le_rfl) (by simp) (G := 0) le_rfl (by simp [cellPartial])
    le_rfl hh member density bound
  rw [hz] at h
  rw [← signed]
  refine (le_abs_self _).trans (h.trans_eq ?_)
  simp [lemma3Cost,particles]

theorem estimate_mode {β σ s : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hs : 0 ≤ s) :
    |signedInteraction μ force (heatProfile σ s) (fun j => cellPartial j (heatProfile σ s))| ≤
      β / 4 * sliceFisher particles (jointLogGradient joint shearBasis) shearBasis
        (heatProfile σ s) (fun j => cellPartial j (heatProfile σ s)) 0 +
      32 * exp 1 ^ 2 * lemma3Cost 2 β (1/2) (heatAmplitude σ s * k)
        (heatAmplitude σ s * k ^ 2) (frobeniusNegativeNorm force) k *
        (particleEntropy (torusVolume 2) joint (heatProfile σ s) + 1/2) := by
  have h := heat_reference hσ s
  have ht : s ∈ Icc 0 s := ⟨hs,le_rfl⟩
  have ha := heatAmplitude_pos σ s
  have hk := k_pos
  have hest := lemma3_smooth (by decide) hβ shearBasis_orthonormal probability (h.slice s)
    (by norm_num : (0 : ℝ) < 1/2) (h.lower s ht) (h.mass s ht)
    (mul_nonneg ha.le hk.le) (slope σ s) (mul_nonneg ha.le (sq_nonneg _))
    (curvature_bound σ s) member density bound
  simpa only [μ,particles,Nat.cast_ofNat] using hest

end
end Checks.Compression
end JabinWang
