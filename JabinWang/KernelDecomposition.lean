import JabinWang.NegativeSobolev
import JabinWang.DiagonalVersion
import JabinWang.PeriodicPrimitive

/-!
# The singular kernel decomposition in section 2.6

Choose near-minimizing potentials for the kernel and its divergence.
After centering the vector potential, a periodic primitive absorbs it
into the original matrix potential. This leaves a matrix of zero double
divergence. Both representatives vanish at the origin.
-/

namespace JabinWang
open MeasureTheory Set

abbrev KernelDistribution (d : ℕ) := CellAction d (Fin d)

variable {d : ℕ} {κ : KernelDistribution d} {B : ℝ}

/-- Scalar distribution obtained by applying the vector action to the
negative gradient of a periodic test. -/
noncomputable def kernelDiv (κ : KernelDistribution d) : CellAction d Unit :=
  fun _ φ => -(∑ i, κ i (cellPartial i φ))

/-- The norm in Theorem 1, using entrywise L-infinity bounds. -/
noncomputable def kernelNorm (κ : KernelDistribution d) : ℝ :=
  negativeNorm κ + negativeNorm (kernelDiv κ)

theorem kernelNorm_nonneg (κ : KernelDistribution d) : 0 ≤ kernelNorm κ :=
  add_nonneg (negativeNorm_nonneg _) (negativeNorm_nonneg _)

/-- Distributional identities and uniform representative bounds for
the two parts of the kernel. -/
structure KernelSplit (κ : KernelDistribution d) (W : Fin d → Fin d → Cell d → ℝ)
    (U : Fin d → Cell d → ℝ) (B : ℝ) : Prop where
  matrix_meas : ∀ i j, Measurable (W i j)
  matrix_per : ∀ i j, ∀ b : Fin d → ℤ, Function.Periodic (W i j) (fun l => (b l : ℝ))
  matrix_bound : ∀ i j x, |W i j x| ≤ B
  matrix_zero : ∀ i j, W i j 0 = 0
  vector_meas : ∀ i, Measurable (U i)
  vector_per : ∀ i, ∀ b : Fin d → ℤ, Function.Periodic (U i) (fun l => (b l : ℝ))
  vector_bound : ∀ i x, |U i x| ≤ B
  vector_zero : ∀ i, U i 0 = 0
  mean_zero : ∀ i, (∫ x, U i x ∂torusVolume d) = 0
  action : ∀ i φ, PeriodicTest φ → κ i φ =
    (∫ x, U i x * φ x ∂torusVolume d) -
      ∑ j, ∫ x, W i j x * cellPartial j φ x ∂torusVolume d
  divergence : ∀ φ, PeriodicTest φ → kernelDiv κ () φ =
    -(∑ j, ∫ x, U j x * cellPartial j φ x ∂torusVolume d)

theorem KernelSplit.double {W U} (h : KernelSplit κ W U B)
    (φ : Cell d → ℝ) (hφ : PeriodicTest φ) :
    (∑ i, ∑ j, ∫ x, W i j x * cellPartial j (cellPartial i φ) x ∂torusVolume d) = 0 := by
  have he := h.divergence φ hφ
  simp only [kernelDiv, neg_inj, fun i => h.action i _ (hφ.partial i),
    Finset.sum_sub_distrib, sub_eq_self] at he
  exact he

private theorem potential_test_integrable {f φ : Cell d → ℝ}
    (hm : Measurable f) (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ B) (hφ : PeriodicTest φ) :
    Integrable (fun x => f x * φ x) (torusVolume d) := by
  refine (hφ.integrable.norm.const_mul B).mono'
    (hm.mul hφ.1.continuous.measurable).aestronglyMeasurable ?_
  filter_upwards [hb] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Subtracting the cell average preserves the derivative pairing and
costs at most a factor two in the essential bound. -/
private theorem centered_version [Nonempty (Fin d)] {f : Cell d → ℝ}
    (hB : 0 ≤ B) (hm : Measurable f)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ B) :
    ∃ g, Measurable g ∧ (∀ b : Fin d → ℤ, Function.Periodic g (fun j => (b j : ℝ))) ∧
      (∀ x, |g x| ≤ 2 * B) ∧ g 0 = 0 ∧ (∫ x, g x ∂torusVolume d) = 0 ∧
      ∀ (φ : Cell d → ℝ), PeriodicTest φ → ∀ j,
        (∫ x, g x * cellPartial j φ x ∂torusVolume d) =
          ∫ x, f x * cellPartial j φ x ∂torusVolume d := by
  let m := ∫ x, f x ∂torusVolume d
  have hi : Integrable f (torusVolume d) := Integrable.of_bound hm.aestronglyMeasurable B hb
  have hm' : |m| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const B) hb).trans_eq ?_
    rw [integral_const, measureReal_univ_eq_one, one_smul]
  have hper (b : Fin d → ℤ) :
      Function.Periodic (fun x => f x - m) (fun j => (b j : ℝ)) :=
    fun x => congrArg (· - m) (hp b x)
  have hbd : ∀ᵐ x ∂torusVolume d, |f x - m| ≤ 2 * B := by
    filter_upwards [hb] with x hx
    exact (abs_sub _ _).trans ((add_le_add hx hm').trans_eq (two_mul B).symm)
  obtain ⟨g, hgm, hgp, hgb, hg₀, he⟩ := periodic_zero_version
    (mul_nonneg zero_le_two hB) (hm.sub measurable_const) hper hbd
  refine ⟨g, hgm, hgp, hgb, hg₀, ?_, ?_⟩
  · rw [integral_congr_ae he, integral_sub hi (integrable_const _),
      integral_const, measureReal_univ_eq_one, one_smul]
    exact sub_self _
  · intro φ hφ j
    refine (integral_congr_ae (he.mul (ae_eq_refl (cellPartial j φ)))).trans ?_
    change (∫ x, (f x - m) * cellPartial j φ x ∂torusVolume d) = _
    simp_rw [sub_mul]
    rw [integral_sub (potential_test_integrable hm hb (hφ.partial j))
      ((hφ.partial j).integrable.const_mul _), integral_const_mul, hφ.integral_partial j,
      mul_zero, sub_zero]

/-- Definition 1 for both distributions supplies the bounded potentials
in section 2.6, including when either norm vanishes. -/
theorem kernel_decomposition (hκ : NegSobolev κ) (hdiv : NegSobolev (kernelDiv κ)) :
    ∃ W U, KernelSplit κ W U (4 * kernelNorm κ) := by
  obtain ⟨A, ⟨hA, V, hV, hv⟩, hA'⟩ := hκ.near
  obtain ⟨C, ⟨hC, Z, hZ, hz⟩, hC'⟩ := hdiv.near
  have hU (i : Fin d) := by
    letI : Nonempty (Fin d) := ⟨i⟩
    exact centered_version hC (hz () i).1 (hz () i).2.1 (hz () i).2.2
  choose U hUm hUp hUb hU₀ hmean hderiv using hU
  have h2C := mul_nonneg zero_le_two hC
  choose L hLm hLp hLb hL using fun i =>
    exists_periodic_primitive h2C (hUm i) (hUp i) (hUb i) (hmean i)
  have hW (i j : Fin d) := by
    letI : Nonempty (Fin d) := ⟨i⟩
    have hper (b : Fin d → ℤ) : Function.Periodic
        (fun x => V i j x - L i j x) (fun l => (b l : ℝ)) :=
      fun x => congrArg₂ (· - ·) ((hv i j).2.1 b x) (hLp i j b x)
    have hb : ∀ᵐ x ∂torusVolume d, |V i j x - L i j x| ≤ A + 2 * C := by
      filter_upwards [(hv i j).2.2] with x hx
      exact (abs_sub _ _).trans (add_le_add hx (hLb i j x))
    exact periodic_zero_version (add_nonneg hA h2C) ((hv i j).1.sub (hLm i j)) hper hb
  choose W hWm hWp hWb hW₀ he using hW
  have hsize : A + 2 * C ≤ 4 * kernelNorm κ := by
    unfold kernelNorm
    linarith only [hA, hA', hC']
  refine ⟨W, U, hWm, hWp, fun i j x => (hWb i j x).trans hsize, hW₀, hUm, hUp,
    fun i x => (hUb i x).trans ((le_add_of_nonneg_left hA).trans hsize), hU₀, hmean, ?_, ?_⟩
  · intro i φ hφ
    have hact (j : Fin d) :
        (∫ x, W i j x * cellPartial j φ x ∂torusVolume d) =
          (∫ x, V i j x * cellPartial j φ x ∂torusVolume d) -
          (∫ x, L i j x * cellPartial j φ x ∂torusVolume d) := by
      refine (integral_congr_ae ((he i j).mul (ae_eq_refl (cellPartial j φ)))).trans ?_
      change (∫ x, (V i j x - L i j x) * cellPartial j φ x ∂torusVolume d) = _
      simp_rw [sub_mul]
      exact integral_sub (potential_test_integrable (hv i j).1 (hv i j).2.2 (hφ.partial j))
        (potential_test_integrable (hLm i j) (ae_of_all _ (hLb i j)) (hφ.partial j))
    simp_rw [hV i φ hφ, hL i φ hφ, hact, Finset.sum_sub_distrib]
    ring
  · intro φ hφ
    rw [hZ () φ hφ]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => (hderiv j φ hφ j).symm)

end JabinWang
