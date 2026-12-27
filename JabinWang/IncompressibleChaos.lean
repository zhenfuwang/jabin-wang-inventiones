import JabinWang.Proposition1
import JabinWang.UniformRigidity
import JabinWang.SelectedFamily

/-!
# An exact time supremum for the uniform comparison
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ}

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}

theorem particleKL_uniform (a : (Fin N → Cell d) → ℝ) :
    particleKL (torusVolume d) a (fun _ => 1) =
      absoluteKL (Measure.pi fun _ => torusVolume d) a / N := by
  have he : productDensity N (fun _ : Cell d => (1 : ℝ)) = fun _ => 1 := by
    funext x
    simp [productDensity]
  rw [particleKL, he, absoluteKL]

/-- Incompressibility makes the maximal relative entropy with respect
to the uniform density exactly its initial value. No symmetry or lower
bound on the initial density is needed for the equality. -/
theorem Proposition1Solution.incompressible
    (h : Proposition1Solution p ρ w e F 0 κ σ σN T)
    (ht : 0 ≤ T) (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (hF : BoundedDivergence F 0 e) :
    let H := absoluteKL (Measure.pi fun _ => torusVolume d) p / N
    intervalKL ρ (fun _ _ => 1) T = H ∧
      (ExchangeableDensity (torusVolume d) p → ∀ k, 0 < k →
        intervalMarginalError k ρ (fun _ _ => 1) T ≤ (2 * k * H) ^ (1 / 2 : ℝ)) := by
  intro H
  have hi : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) =
      absoluteKL (Measure.pi fun _ => torusVolume d) p := densityKL_congr h.initial_law (ae_eq_refl _)
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) : particleKL (torusVolume d) (ρ s) (fun _ => 1) ≤ H := by
    have hb := h.energy hσ le_rfl he hk hd.div_mem hF hs
    dsimp only [EntropyFisherBound] at hb
    rw [hi,hd.production_zero,mul_zero,ENNReal.ofReal_zero,add_zero] at hb
    rw [particleKL_uniform]
    exact ENNReal.div_le_div_right ((le_add_right le_rfl).trans hb) _
  refine ⟨le_antisymm (iSup₂_le hu) ?_, fun hx k hpos => iSup₂_le fun s hs => ?_⟩
  · apply le_iSup₂_of_le 0 (left_mem_Icc.mpr ht)
    exact le_of_eq (by rw [particleKL_uniform,hi])
  exact ((h.symmetric hx s hs).marginalError_le hpos (ae_of_all _ (h.nonneg s)) (h.mass s hs)
    h.measurable.of_uncurry_left (fun _ => zero_lt_one) measurable_const (by simp)).trans
    (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (hu s hs) (zero_le _)) (by norm_num))

end JabinWang
