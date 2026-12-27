import JabinWang.PairLinearity
import JabinWang.PairSeminorm
import JabinWang.Proposition1Ten

/-!
# The pair product as a bounded linear map

The estimate on the unit ball extends to the full test space.
First decrease the normalizing constant to the L² norm of a given
envelope, then take the infimum over envelopes. Both steps remain
valid for a test of seminorm zero.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {ν : Measure (ℝ × (Fin 2 → Cell d))}
  {κ : KernelDistribution d} {t : ℝ}

theorem PairInteraction.of_unit (ha : SmoothKernelApproximation (regularizedKernel κ) κ)
    (h : ∀ φ D M, PairSobolev φ D M t → PairProduct ν φ κ) : PairInteraction ν κ t := by
  refine ⟨ha, ?_⟩
  intro φ hφ
  obtain ⟨D, M, hM⟩ := mem_pairTestSpace.mp hφ
  let B := pairEnvelopeNorm M t + 1
  have hn : 0 ≤ pairEnvelopeNorm M t := ENNReal.toReal_nonneg
  have hb : 0 < B := by unfold B; positivity
  have hi := hM.normalize hb (hM.norm_sq.symm.trans_le
    (pow_le_pow_left₀ hn (le_add_of_nonneg_right zero_le_one) 2))
  simpa only [smul_inv_smul₀ hb.ne'] using (h _ _ _ hi).smul ha B

theorem PairInteraction.bound (h : PairInteraction ν κ t) {C : ℝ}
    (hC : ∀ φ D M, PairSobolev φ D M t → pairKernelNorm ν φ κ ≤ C)
    (g : pairTestSpace d t) :
    Real.sqrt (∑ i, h.linear g i ^ 2) ≤ pairTestSeminorm d t g * C := by
  let v := pairKernelNorm ν g.val κ
  let S := {r : ℝ | v ≤ r * C}
  have hc : IsClosed S := isClosed_le continuous_const (continuous_id.mul continuous_const)
  refine PairSize.closed g hc fun D M hM => ?_
  have hn : 0 ≤ pairEnvelopeNorm M t := ENNReal.toReal_nonneg
  have hs : Ioi (pairEnvelopeNorm M t) ⊆ S := by
    intro B hB
    have hb : 0 < B := hn.trans_lt hB
    have hi := hM.normalize hb (hM.norm_sq.symm.trans_le (pow_le_pow_left₀ hn hB.le 2))
    have hh := hC _ _ _ hi
    rw [(h.test _ g.property).limit.norm_smul h.approximation,
      abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb] at hh
    exact hh
  exact closure_minimal hs hc (by simp only [closure_Ioi, mem_Ici, le_refl])

/-- Null changes of a test on the time-space cylinder have no effect.
This includes changes at every point of a spatial collision set. -/
theorem PairInteraction.congr_volume {ρ : ℝ → (Fin N → Cell d) → ℝ}
    {s : ℝ} {a : Fin 2 ↪ Fin N} (h : PairInteraction (marginalLaw ρ s a) κ t)
    (hs : s ≤ t) {g f : pairTestSpace d t}
    (he : Function.uncurry g.val =ᵐ[(volume.restrict (Ioc 0 t)).prod volume]
      Function.uncurry f.val) :
    h.linear g = h.linear f := by
  refine h.congr ?_
  have ht : volume.restrict (Ioc 0 s) ≪ volume.restrict (Ioc 0 t) :=
    Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono (Ioc_subset_Ioc_right hs) le_rfl)
  exact (withDensity_absolutelyContinuous _ _).ae_le ((ht.prod (joint_volume_ac 2 d)).ae_le he)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {s σ σN : ℝ}

/-- Well-definedness of the full linear product does not require exchangeability. -/
theorem proposition1_product (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EntropySolution ρ e F f κ σN t) (hs : s ∈ Icc 0 t) (a : Fin 2 ↪ Fin N) :
    PairInteraction (marginalLaw ρ s a) κ t := by
  have hn : 0 < N := (Nat.zero_le _).trans_lt (a 0).isLt
  refine .of_unit (regularizedKernel_approximation hk hd) fun φ D M hφ => ?_
  exact (proposition1_ten_average hn ht hσ le_rfl e hk hd hF h0 h hφ hs).2.1 a

/-- A single linear map and a uniform bound on all pair tests. -/
theorem proposition1_operator (ht : 0 < t) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EntropySolution ρ e F f κ σN t) (hex : ExchangeableOn ρ t)
    (hs : s ∈ Icc 0 t) (a : Fin 2 ↪ Fin N) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    let C := frobeniusNegativeNorm κ *
      (1 + s + fisherBudget N (logPairing m (ρ 0) (ρ 0)) κ f σ s)
    ∃ L : PairInteraction (marginalLaw ρ s a) κ t, ∀ g : pairTestSpace d t,
      Real.sqrt (∑ i, L.linear g i ^ 2) ≤ pairTestSeminorm d t g * C := by
  intro m C
  have L := proposition1_product ht (hσ.trans_le hle) e hk hd hF h0 h hs a
  exact ⟨L, L.bound (C := C) fun _ _ _ hφ =>
    (proposition1_ten ht hσ hle e hk hd hF h0 h hex hφ hs a).2.1⟩

end JabinWang
