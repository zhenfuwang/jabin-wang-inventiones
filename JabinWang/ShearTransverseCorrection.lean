import JabinWang.ShearTransverseBounds
import JabinWang.UniformFormApproximation
import JabinWang.DyadicGradient

/-!
# Uniform transverse bounds for divergence-preserving smoothing
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

variable {V : Fin (m+1) → Cell (m+1) → ℝ} {G : ℕ → Cell (m+1) → E}

open FieldCorrection

theorem correction_bound (hv : FieldCorrection V f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂torusVolume (m+1), ∀ j, |V j x| ≤ D := by
  let B (j) := (eLpNorm (V j) ⊤ (torusVolume (m+1))).toReal
  have hb (j) : 0 ≤ B j := ENNReal.toReal_nonneg
  refine ⟨∑ j, B j,Finset.sum_nonneg fun _ _ => hb _,ae_all_iff.mpr fun j => ?_⟩
  have ht : ∀ᵐ x ∂torusVolume (m+1), ‖V j x‖ₑ ≤ eLpNorm (V j) ⊤ (torusVolume (m+1)) := by
    rw [eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  filter_upwards [ht] with x hx
  refine le_trans ?_ (Finset.single_le_sum (f := B) (fun _ _ => hb _) (Finset.mem_univ j))
  simpa only [toReal_enorm', Real.norm_eq_abs] using ENNReal.toReal_mono (hv.bounded j).2.ne hx

/-- The correction is independent of the smoothing scale. Only the
transverse projections of the remainder need a uniform bound. -/
theorem correction_transverse (he : Orthonormal ℝ e)
    (hH : BoundedDivergence H f e) (ht : TransverseField H e A)
    (hv : FieldCorrection V f) :
    ∃ D : ℝ, ∀ n, TransverseField
      (PeriodicFlow.smoothField e (coefficient H e V n)) e D := by
  obtain ⟨B,hB,hv'⟩ := correction_bound hv
  have hC := add_nonneg ht.nonneg hB
  have hb (j : Fin m) : ∀ᵐ x ∂volume, ‖remainder H e V j.succ x‖ ≤ A+B := by
    refine periodic_ae_bound (invariant hH hv j.succ) ?_
    filter_upwards [ht.bound,hv'] with x hx hx'
    exact (abs_sub _ _).trans (add_le_add (hx j) (hx' _))
  refine ⟨B+(A+B),fun n => ⟨add_nonneg hB hC,?_⟩⟩
  filter_upwards [hv'] with x hx
  intro j
  change |fieldComponent _ _ _ _| ≤ _
  rw [PeriodicFlow.smooth_component he,coefficient]
  exact (abs_add_le _ _).trans (add_le_add (hx _) (smoothSeq_bound_of_ae hC (hb j) n x))

end Shear

end

end JabinWang
