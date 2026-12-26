import JabinWang.ParticleRows

/-!
# Equation (6) before centering

The particle drift uses the field F and the two empirical potentials of
K. Integrating the divergence of the matrix against the density times a
test gradient gives the negative matrix term. No reference law occurs
in this action.
-/

namespace JabinWang
open MeasureTheory Finset InteractionFields
open scoped RealInnerProductSpace ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The uncentered action of the external field, vector potential and
distributional matrix divergence on a smooth test. -/
noncomputable def uncenteredDrift (μ : Measure (ℝ × (Fin N → Cell d)))
    (F : Cell d → E) (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (e : Fin d → E) (u : Fin N → ℝ × (Fin N → Cell d) → E)
    (T : TestData (Fin N → Cell d) E N) : ℝ :=
  let H := weightedTestDerivative e u T.grad ((torusTests N e).hessian T)
  ∑ i, ((∫ z, ⟪F (z.2 i), T.grad i z⟫ ∂μ) +
    (∑ j, ∫ z, ⟪T.grad i z, e j⟫ * particleRow (U j) i z ∂μ) -
    ∑ k, ∫ z, H i k z *
      particleRow (W (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) i z ∂μ)

variable {μ : Measure (ℝ × (Fin N → Cell d))} [IsFiniteMeasure μ]
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {F : Cell d → E} {e : Fin d → E}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d} {K M : ℝ}
  {T : TestData (Fin N → Cell d) E N}

/-- Data for evaluating the reference averages on the time support of a law. -/
structure RowReference (μ : Measure (ℝ × (Fin N → Cell d))) (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (M : ℝ) : Prop where
  density : Measurable (Function.uncurry r)
  grad : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2)
  spatial : ∀ᵐ z ∂μ, SpatialSobolev (r z.1) (P z.1) M
  pos : ∀ᵐ z ∂μ, ∀ᵐ y ∂volume, 0 ≤ r z.1 y

/-- Pairing the mean velocity gives the vector mean and a sum of differentiated
matrix convolutions. -/
theorem RowReference.velocity (h : RowReference μ r P M) (hk : KernelSplit κ W U K)
    (i : Fin N) {v : ℝ × (Fin N → Cell d) → E} (hv : MemLp v ∞ μ)
    (hF : Integrable (fun z => F (z.2 i)) μ) (e : Fin d → E) :
    (∫ z, ⟪F (z.2 i) + meanVelocity W U r P e z.1 (z.2 i), v z⟫ ∂μ) =
      (∫ z, ⟪F (z.2 i), v z⟫ ∂μ) +
      (∑ j, ∫ z, ⟪v z, e j⟫ * particleConv (U j) r i z ∂μ) +
      ∑ k : Fin (d * d), ∫ z, ⟪v z, e (finProdFinEquiv.symm k).1⟫ *
        particleConv (W (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
          (fun q => (P q).grad (finProdFinEquiv.symm k).2) i z ∂μ := by
  let A := fun j z => ⟪v z, e j⟫ * particleConv (U j) r i z
  let B := fun j l z => ⟪v z, e j⟫ * particleConv (W j l) (fun q => (P q).grad l) i z
  have hb (j) : Integrable (fun z => ⟪v z, e j⟫) μ :=
    (hv.inner_const (𝕜 := ℝ) (e j)).integrable le_top
  have ha (j) (_ : j ∈ univ) : Integrable (A j) μ :=
    (hb j).mul_of_top_left (particleConv_memLp (hk.vector_meas j) (hk.vector_per j)
      (hk.vector_bound j) h.density (h.spatial.mono fun _ hs => hs.density) i)
  have hm (j l) (_ : l ∈ univ) : Integrable (B j l) μ :=
    (hb j).mul_of_top_left (particleConv_memLp (r := fun q => (P q).grad l)
      (hk.matrix_meas j l) (hk.matrix_per j l) (hk.matrix_bound j l)
      (h.grad l) (h.spatial.mono fun _ hs => hs.grad l) i)
  have he (z) : ⟪F (z.2 i) + meanVelocity W U r P e z.1 (z.2 i), v z⟫ =
      ⟪F (z.2 i), v z⟫ + (∑ j, A j z) + ∑ j, ∑ l, B j l z := by
    simp only [meanVelocity, inner_add_right, inner_sum, real_inner_smul_right, mul_add,
      mul_sum, sum_add_distrib, A, B, particleConv, real_inner_comm (v z), mul_comm, add_assoc]
  simp_rw [he]
  erw [integral_add ((integrable_inner_of_top hF hv).add (integrable_finset_sum univ ha))
    (integrable_finset_sum univ fun j _ => integrable_finset_sum univ (hm j)),
    integral_add (integrable_inner_of_top hF hv) (integrable_finset_sum univ ha),
    integral_finset_sum univ ha, integral_finset_sum univ
      (fun j _ => integrable_finset_sum univ (hm j)), ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, integral_finset_sum univ (hm _), A, B]

/-- Removing the vector mean subtracts one copy of its convolution. -/
theorem RowReference.vector (h : RowReference μ r P M) (hk : KernelSplit κ W U K)
    (hU : ∀ s, (P s).U = fun j x y => U j (x - y))
    (i : Fin N) {v : ℝ × (Fin N → Cell d) → E} (hv : MemLp v ∞ μ) (e : Fin d → E) :
    (∫ z, ⟪vectorCorrection (torusVolume d) r P e i z, v z⟫ ∂μ) =
      (∑ j, ∫ z, ⟪v z, e j⟫ * particleRow (U j) i z ∂μ) -
      ∑ j, ∫ z, ⟪v z, e j⟫ * particleConv (U j) r i z ∂μ := by
  let A := fun j z => ⟪v z, e j⟫ * particleRow (U j) i z
  let B := fun j z => ⟪v z, e j⟫ * particleConv (U j) r i z
  have hb (j) : Integrable (fun z => ⟪v z, e j⟫) μ :=
    (hv.inner_const (𝕜 := ℝ) (e j)).integrable le_top
  have ha (j) (_ : j ∈ univ) : Integrable (A j) μ :=
    (hb j).mul_of_top_left (particleRow_memLp (hk.vector_meas j) (hk.vector_bound j) i)
  have hm (j) (_ : j ∈ univ) : Integrable (B j) μ :=
    (hb j).mul_of_top_left (particleConv_memLp (hk.vector_meas j) (hk.vector_per j)
      (hk.vector_bound j) h.density (h.spatial.mono fun _ hs => hs.density) i)
  change _ = (∑ j, ∫ z, A j z ∂μ) - ∑ j, ∫ z, B j z ∂μ
  rw [← integral_finset_sum univ ha, ← integral_finset_sum univ hm,
    ← integral_sub (integrable_finset_sum univ ha) (integrable_finset_sum univ hm)]
  apply integral_congr_ae
  filter_upwards [h.spatial, h.pos] with z hz hp
  have he (j) := particleConv_eq (hk.vector_per j) i z hz.density hp
  rw [real_inner_comm]
  simp only [vectorCorrection, Pi.sub_apply, empiricalPotential, meanPotential, hU,
    inner_sub_right, inner_sum, real_inner_smul_right, he, A, B, particleRow, mul_comm]

omit [IsFiniteMeasure μ] in
/-- The matrix fluctuation contributes the difference of the empirical
and mean terms, each paired with the same weighted test derivative. -/
theorem RowReference.matrix (h : RowReference μ r P M) (hk : KernelSplit κ W U K)
    (hW : ∀ s, (P s).V = translatedMatrix W)
    (i : Fin N) (k : Fin (d * d)) {H : ℝ × (Fin N → Cell d) → ℝ} (hH : Integrable H μ) :
    let w := W (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    (∫ z, matrixFluctuation (torusVolume d) r P i k z * H z ∂μ) =
      (∫ z, H z * particleRow w i z ∂μ) - ∫ z, H z * particleConv w r i z ∂μ := by
  intro w
  let j := finProdFinEquiv.symm k
  have ha : Integrable (fun z => H z * particleRow w i z) μ :=
    hH.mul_of_top_left (particleRow_memLp (hk.matrix_meas j.1 j.2) (hk.matrix_bound j.1 j.2) i)
  have hb : Integrable (fun z => H z * particleConv w r i z) μ :=
    hH.mul_of_top_left (particleConv_memLp (hk.matrix_meas j.1 j.2) (hk.matrix_per j.1 j.2)
      (hk.matrix_bound j.1 j.2) h.density (h.spatial.mono fun _ hs => hs.density) i)
  rw [← integral_sub ha hb]
  apply integral_congr_ae
  filter_upwards [h.spatial, h.pos] with z hz hp
  rw [matrixFluctuation, empiricalRowMean_centered, hW, mul_comm, mul_sub]
  exact congrArg (fun a => H z * particleRow w i z - H z * a)
    (particleConv_eq (hk.matrix_per j.1 j.2) i z hz.density hp)

end JabinWang
