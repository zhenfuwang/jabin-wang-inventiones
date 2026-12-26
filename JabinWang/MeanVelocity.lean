import JabinWang.KernelFields
import JabinWang.SobolevReference

/-!
# Mean velocity and divergence for the reference equation

After the decomposition of the kernel, one spatial derivative falls on
the density in the matrix contribution. Cell L¹ estimates suffice for
uniform bounds on both the velocity and its divergence.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K t c M : ℝ}
  {P : ℝ → InteractionFields (Cell d) d} {r : ℝ → Cell d → ℝ}

/-- The same spatial Sobolev estimate controls the density and all
coordinates of its weak gradient outside a common null set. -/
theorem SobolevSlab.bounded_density_grad (hr : SobolevSlab r P t c M) (_hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
      |r s x| ≤ C ∧ ∀ j, |(P s).grad j x| ≤ C := by
  refine ⟨sobolevGradientBound d M, ?_⟩
  filter_upwards [hr.spatial] with s hs
  filter_upwards [hs.density.essential_bound hs.grad hs.weak.1,
    ae_all_iff.mpr hs.gradient] with x hx hg
  simpa only [Real.norm_eq_abs] using And.intro hx hg

/-- Reflecting a periodic convolution leaves the L¹ factor untranslated. -/
theorem CellLp.convolution_bound {f k : Cell d → ℝ} (hf : CellLp f M)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ)))
    (hb : ∀ y, |k y| ≤ K) (x : Cell d) :
    |∫ y, k y * f (x - y) ∂torusVolume d| ≤ K * M := by
  have hper (b : Fin d → ℤ) :
      Function.Periodic (fun y => k (x - y) * f y) (fun j => (b j : ℝ)) := by
    intro y
    simp only [sub_add_eq_sub_sub, (hp b).sub_eq, hf.periodic b y]
  have he := integral_cell_sub hper x
  simp only [sub_sub_cancel] at he
  rw [he, ← Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf.first.2 ((abs_nonneg _).trans (hb 0)))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.first.1.norm.const_mul K)
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : Fin d → E}

/-- The reference velocity induced by the vector and matrix potentials. -/
noncomputable def meanVelocity (W : Fin d → Fin d → Cell d → ℝ)
    (U : Fin d → Cell d → ℝ) (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (e : Fin d → E) (q : ℝ) (x : Cell d) : E :=
  ∑ i, ((∫ y, U i y * r q (x - y) ∂torusVolume d) +
    ∑ j, ∫ y, W i j y * (P q).grad j (x - y) ∂torusVolume d) • e i

/-- The spatial bounds hold at every point on almost every time slice. -/
theorem KernelSplit.bounded_mean (hk : KernelSplit κ W U K) (he : Orthonormal ℝ e)
    (hr : SobolevSlab r P t c M) (hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x,
      ‖meanVelocity W U r P e s x‖ ≤ C ∧ |meanDivergence U P s x| ≤ C := by
  let A := K * M
  have hsum {a : Fin d → ℝ} (ha : ∀ j, |a j| ≤ A) : |∑ j, a j| ≤ d * A :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => ha j).trans_eq (by simp))
  have hn : 0 ≤ (d : ℝ) * A := by
    have h : 0 ≤ ∑ _ : Fin d, A := Finset.sum_nonneg fun j _ =>
      mul_nonneg ((abs_nonneg _).trans (hk.vector_bound j 0)) hM
    simpa using h
  refine ⟨d * (A + d * A), ?_⟩
  filter_upwards [hr.spatial] with s hs
  intro x
  constructor
  · unfold meanVelocity
    refine (norm_sum_le _ _).trans ?_
    suffices h : ∀ i, |(∫ y, U i y * r s (x - y) ∂torusVolume d) +
        ∑ j, ∫ y, W i j y * (P s).grad j (x - y) ∂torusVolume d| ≤ A + d * A by
      simp only [norm_smul, he.norm_eq_one, mul_one, Real.norm_eq_abs]
      exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp [mul_add])
    intro i
    refine (abs_add_le _ _).trans (add_le_add
      (hs.density.convolution_bound (hk.vector_per i) (hk.vector_bound i) x) (hsum ?_))
    exact fun j => (hs.grad j).convolution_bound (hk.matrix_per i j) (hk.matrix_bound i j) x
  · refine (hsum ?_).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn) (Nat.cast_nonneg _))
    exact fun j => (hs.grad j).convolution_bound (hk.vector_per j) (hk.vector_bound j) x

end JabinWang
