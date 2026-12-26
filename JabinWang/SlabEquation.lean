import JabinWang.ReferenceSlab
import JabinWang.Definition2

/-!
# The reference equation on the finite time slab

The single-particle equation controls the time derivative through the
spatial Hessian. Its trace and transport identities transfer to each
particle by absolute continuity of the time-position marginals.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped RealInnerProductSpace

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first-order and zeroth-order terms in the reference equation. -/
noncomputable def referenceTransport (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (R : ReferenceEquation (Cell d) E)
    (e : Fin d → E) (s : ℝ) (x : Cell d) : ℝ :=
  (∑ j, ⟪R.drift s x, e j⟫ * (P s).grad j x) + r s x * (R.divF s x + R.divMean s x)

/-- The equation and trace hold almost everywhere for Lebesgue measure
on the slab. These hypotheses are independent of the particle law. -/
structure SlabEquation (r : ℝ → Cell d → ℝ) (P : ℝ → InteractionFields (Cell d) d)
    (R : ReferenceEquation (Cell d) E) (e : Fin d → E) (σ t : ℝ) : Prop where
  trace : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)),
    R.lap z.1 z.2 = ∑ j : Fin d, (P z.1).hess (finProdFinEquiv (j, j)) z.2
  equation : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)),
    R.dt z.1 z.2 + referenceTransport r P R e z.1 z.2 = σ * R.lap z.1 z.2
  bounded : ∃ B : ℝ, ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)),
    |referenceTransport r P R e z.1 z.2| ≤ B

/-- The remaining particle-level assumptions for the distributional
actions of the kernel and the external drift. -/
structure KernelActions {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (ρ : ℝ → (Fin N → X) → ℝ) (r : ℝ → X → ℝ) (u : Fin N → ℝ × (Fin N → X) → E)
    (e : Fin d → E) (P : ℝ → InteractionFields X d) (R : ReferenceEquation X E)
    (s δ : ℝ) : Prop where
  empirical : ∀ i, MemLp (empiricalPotential e P i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  mean : ∀ i, MemLp (meanPotential ν r P e i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  drift : ∀ i, MemLp (R.lift i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  matrix : ∀ i k, AEStronglyMeasurable (matrixFluctuation ν r P i k)
    (particleLaw (Measure.pi fun _ => ν) ρ s)
  external : Integrable (liftSum N R.divF) (particleLaw (Measure.pi fun _ => ν) ρ s)
  convolution : Integrable (liftSum N R.divMean) (particleLaw (Measure.pi fun _ => ν) ρ s)
  empirical_div : DensityDivergencePairing (Measure.pi fun _ => ν) ρ s u (empiricalPotential e P) δ
  mean_div : DensityDivergencePairing (Measure.pi fun _ => ν) ρ s u (meanPotential ν r P e)
    (∫ z, liftSum N R.divMean z ∂particleLaw (Measure.pi fun _ => ν) ρ s)

variable {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E} {e : Fin d → E} {σ s t : ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {u : Fin N → ℝ × (Fin N → Cell d) → E} {δ : ℝ → ℝ}

/-- A bounded transport term leaves only the Hessian contribution to the
growth of the time derivative. -/
theorem SlabEquation.timeGrowth (h : SlabEquation r P R e σ t) :
    ∃ B, TimeGrowth R P t |σ| B := by
  obtain ⟨B, hb⟩ := h.bounded
  refine ⟨B, ?_⟩
  unfold TimeGrowth
  refine Measure.ae_ae_of_ae_prod (p := fun z : ℝ × Cell d =>
    |R.dt z.1 z.2| ≤ |σ| * (∑ k, |(P z.1).hess k z.2|) + B) ?_
  filter_upwards [h.trace, h.equation, hb] with z htr heq hbound
  rw [eq_sub_of_add_eq heq]
  refine (abs_sub _ _).trans (add_le_add ?_ hbound)
  rw [abs_mul, htr]
  exact mul_le_mul_of_nonneg_left
    (abs_trace_le_hessian_sum (d := d) (fun k => (P z.1).hess k z.2)) (abs_nonneg _)

/-- A single-particle identity on the slab holds under every particle
time-position marginal up to every earlier endpoint. -/
theorem particleLaw_ae_timePosition (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (hs : s ∈ Icc 0 t) {F : ℝ × Cell d → Prop}
    (h : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)), F z) :
    ∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s, ∀ i, F (timePosition i z) := by
  rw [Measure.restrict_prod_eq_prod_univ] at h
  rw [ae_all_iff]
  intro i
  have hπ : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hmap := ae_of_ae_map hπ.aemeasurable
    ((timePosition_ac ρ s i).ae_le (ae_imp_of_ae_restrict h))
  filter_upwards [hmap, particleLaw_time (Measure.pi fun _ => torusVolume d) ρ s] with z hz hzs
  exact hz ⟨Icc_subset_Icc_right hs.2 hzs, mem_univ _⟩

private theorem transport_score (z : ℝ × (Fin N → Cell d)) (i : Fin N)
    (hr : 0 < r z.1 (z.2 i)) :
    referenceTransport r P R e z.1 (z.2 i) =
      r z.1 (z.2 i) * ⟪R.drift z.1 (z.2 i), referenceScore e r P i z⟫ +
      r z.1 (z.2 i) * (R.divF z.1 (z.2 i) + R.divMean z.1 (z.2 i)) := by
  simp only [referenceTransport, referenceScore, inner_sum, real_inner_smul_right, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, mul_div_cancel₀ _ hr.ne', mul_comm]

private theorem particle_reference (h : SlabEquation r P R e σ t)
    (ρ : ℝ → (Fin N → Cell d) → ℝ) (hs : s ∈ Icc 0 t)
    (hr : ∀ s ∈ Icc 0 t, ∀ x, 0 < r s x) :
    ∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s, ∀ i : Fin N,
      R.dt z.1 (z.2 i) + r z.1 (z.2 i) * ⟪R.drift z.1 (z.2 i), referenceScore e r P i z⟫ +
        r z.1 (z.2 i) * (R.divF z.1 (z.2 i) + R.divMean z.1 (z.2 i)) = σ * R.lap z.1 (z.2 i) := by
  have hpart := particleLaw_ae_timePosition ρ hs h.equation
  simp only [timePosition] at hpart
  filter_upwards [hpart, particleLaw_time (Measure.pi fun _ => torusVolume d) ρ s] with z hz hzs
  intro i
  rw [add_assoc, ← transport_score (R := R) (P := P) (e := e) z i
    (hr _ (Icc_subset_Icc_right hs.2 hzs) _)]
  exact hz i

/-- The one-particle equation supplies both identities needed in the
particle weak formulation, with no common exceptional set over tests. -/
theorem SlabEquation.data (h : SlabEquation r P R e σ t)
    (hr : ∀ s ∈ Icc 0 t, ∀ x, 0 < r s x)
    (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ r u e P R s (δ s)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s) := by
  filter_upwards [hK, ae_restrict_mem measurableSet_Icc] with s hk hs
  have htr := particleLaw_ae_timePosition ρ hs h.trace
  simp only [timePosition] at htr
  exact ⟨hk.empirical, hk.mean, hk.drift, hk.matrix, hk.external, hk.convolution,
    htr, particle_reference h ρ hs hr, hk.empirical_div, hk.mean_div⟩

end JabinWang
