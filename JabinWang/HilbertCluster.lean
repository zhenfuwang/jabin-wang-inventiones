import JabinWang.L1Dual

/-!
# Weak limits along an ultrafilter in a real Hilbert space
-/

namespace JabinWang

open MeasureTheory Filter Finset
open scoped RealInnerProductSpace Topology ENNReal

variable {X ι α : Type*} [MeasurableSpace X] {m : Measure X}
  {U : Ultrafilter α} {C : ℝ}

/-- All components and all test functions can use the same ultrafilter.
Only the scalar pairings need compactness. -/
theorem hilbert_cluster {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (U : Ultrafilter α)
    {f : α → E} (hf : ∀ i, ‖f i‖ ≤ C) :
    ∃ v : E, ∀ p : E, Tendsto (fun i => ⟪f i,p⟫) (U : Filter α) (𝓝 ⟪v,p⟫) := by
  have hb (p : E) (i) : |⟪f i,p⟫| ≤ C * ‖p‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hf i) (norm_nonneg _))
  have hex (p : E) : ∃ a, Tendsto (fun i => ⟪f i,p⟫) (U : Filter α) (𝓝 a) := by
    have ht : ∀ᶠ i in (U : Filter α), ⟪f i,p⟫ ∈ Set.Icc (-(C * ‖p‖)) (C * ‖p‖) :=
      Eventually.of_forall fun i => abs_le.mp (hb p i)
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => ⟪f i,p⟫) ht
    exact ⟨a,ha⟩
  choose a ha using hex
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' := fun p q => tendsto_nhds_unique (ha (p+q))
        (by simpa only [inner_add_right] using (ha p).add (ha q))
      map_smul' := fun c p => tendsto_nhds_unique (ha (c • p))
        (by simpa only [real_inner_smul_right,RingHom.id_apply,smul_eq_mul]
          using (ha p).const_mul c) }
  have hL (p : E) : ‖L p‖ ≤ C * ‖p‖ := by
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' (ha p).abs (hb p)
  let A := L.mkContinuous C hL
  refine ⟨(InnerProductSpace.toDual ℝ E).symm A,fun p => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ha p

/-- Scalar L² compactness for a uniformly bounded family. -/
theorem bounded_l2_cluster [IsProbabilityMeasure m]
    (U : Ultrafilter α) {f : α → X → ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ C) :
    ∃ v, MemLp v 2 m ∧ ∀ p, MemLp p 2 m →
      Tendsto (fun i => ∫ x, f i x * p x ∂m) (U : Filter α)
        (𝓝 (∫ x, v x * p x ∂m)) := by
  have hf (i) : MemLp (f i) 2 m := MemLp.of_bound (hm i).aestronglyMeasurable C
    (ae_of_all _ (hb i))
  have hu (i) : ‖(hf i).toLp (f i)‖ ≤ C := by
    rw [Lp.norm_toLp]
    apply ENNReal.toReal_le_of_le_ofReal hC
    have ha : ∀ᵐ x ∂m, ‖f i x‖ ≤ C := ae_of_all _ (hb i)
    simpa using eLpNorm_le_of_ae_bound (p := 2) ha
  obtain ⟨v,hv⟩ := hilbert_cluster U hu
  refine ⟨v,Lp.memLp v,fun p hp => ?_⟩
  have he (g : Lp ℝ 2 m) {u : X → ℝ} (h : g =ᵐ[m] u) :
      ⟪g,hp.toLp p⟫ = ∫ x, u x * p x ∂m := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hp.coeFn_toLp,h] with x hx hx'
    simp [hx,hx',mul_comm]
  have h := hv (hp.toLp p)
  simp only [fun i => he _ (hf i).coeFn_toLp,he v (ae_eq_refl _)] at h
  exact h
end JabinWang
