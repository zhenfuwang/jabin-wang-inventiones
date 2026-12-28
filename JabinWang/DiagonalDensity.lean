import JabinWang.IntegrableKernel
import JabinWang.DiagonalVersion
import JabinWang.FunctionKernel
import JabinWang.ReflectedSobolev

/-!
# An essentially bounded kernel with its diagonal set to zero
-/

namespace JabinWang

open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d N : ℕ} {ι : Type*} [Fintype ι] {A : CellAction d ι} {B : ℝ}
  {V : ι → Fin d → Cell d → ℝ}

/-- The Euclidean norm is bounded before choosing versions. -/
structure BoundedKernelDensity (A : CellAction d ι) (L : ι → Cell d → ℝ)
    (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  density : ∀ a, KernelDensity A a (L a)
  bound : ∀ᵐ x ∂torusVolume d, ∑ a, L a x ^ 2 ≤ B ^ 2

structure DiagonalDensity (A : CellAction d ι) (L : ι → Cell d → ℝ)
    (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  density : ∀ a, KernelDensity A a (L a)
  bound : ∀ x, ∑ a, L a x ^ 2 ≤ B ^ 2
  zero : ∀ a, L a 0 = 0

variable {L : ι → Cell d → ℝ}

theorem BoundedKernelDensity.diagonal [Nonempty (Fin d)] (h : BoundedKernelDensity A L B) :
    ∃ U, DiagonalDensity A U B := by
  let Q := fun x => ∑ a, L a x ^ 2
  have hm : Measurable Q := Finset.measurable_sum _ fun a _ =>
    (h.density a).measurable.pow_const _
  have hp (b : Fin d → ℤ) (x : Cell d) : Q (x + fun l => (b l : ℝ)) = Q x := by
    simp only [Q, fun a => (h.density a).periodic b x]
  obtain ⟨χ,hχ,hper,hb,hz,he⟩ := periodic_zero_version (d := d)
    (f := fun _ => (1 : ℝ)) zero_le_one measurable_const
      (fun _ _ => rfl) (ae_of_all _ fun _ => by simp)
  let U := fun a x => if Q x ≤ B ^ 2 then χ x * L a x else 0
  have hu (a) : U a =ᵐ[torusVolume d] L a := by
    filter_upwards [he,h.bound] with x hx hy
    simp only [U,if_pos (show Q x ≤ B ^ 2 from hy),hx,one_mul]
  refine ⟨U,h.nonneg,?_,?_,?_⟩
  · intro a
    refine ⟨Measurable.ite (measurableSet_le hm measurable_const)
      (hχ.mul (h.density a).measurable) measurable_const,?_,
      (h.density a).integrable.congr (hu a).symm,?_⟩
    · intro b x
      simp only [U,hp,hper b x,(h.density a).periodic b x]
    · intro φ hφ
      exact ((h.density a).action φ hφ).trans (integral_congr_ae
        ((hu a).symm.mul (ae_eq_refl φ)))
  · intro x
    by_cases hx : Q x ≤ B ^ 2
    · refine le_trans (sum_le_sum fun a _ => ?_) hx
      apply sq_le_sq.mpr
      simp only [U,if_pos hx,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb x)
    · simp [U,hx,sq_nonneg]
  · intro a
    simp [U,hz]

namespace DiagonalDensity

theorem entry (h : DiagonalDensity A L B) (a : ι) (x : Cell d) : |L a x| ≤ B := by
  refine le_of_sq_le_sq ?_ h.nonneg
  rw [sq_abs]
  exact (single_le_sum (f := fun k => L k x ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ a)).trans (h.bound x)

theorem convolution {r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
    (h : DiagonalDensity A L B) (hr : TorusW11 r g) (a : ι) (x : Cell d) :
    kernelConvolution A a r x = ∫ y, L a y * r (x-y) ∂torusVolume d := by
  have hu : MemLp (L a) ∞ (torusVolume d) :=
    memLp_top_of_bound (h.density a).measurable.aestronglyMeasurable B (ae_of_all _ (h.entry a))
  have hp := hr.reflect x
  have ht := ((smoothSeq_torus_L1 hp.locally_integrable).smul_of_bounded hu).integral
  rw [hr.convolution_eq,sobolevAction]
  refine Tendsto.limUnder_eq (ht.congr' ?_)
  exact Eventually.of_forall fun n => ((h.density a).action _ (hp.test n)).symm

theorem empirical {μ : Measure (ℝ × (Fin N → Cell d))}
    {b : ℝ × (Fin N → Cell d) → ℝ} (h : DiagonalDensity A L B)
    (hac : RelativeAC μ) (a : ι) (i : Fin N) (hb : Integrable b μ) :
    particleAction μ A a i b = ∫ z, b z * particleRow (L a) i z ∂μ :=
  (particleAction_of_function (h.density a).action (h.density a).measurable
    (h.density a).periodic (h.entry a) hac i hb).trans
    (pairRow_eq i hb (h.density a).measurable (h.entry a) (h.zero a))

end DiagonalDensity
end JabinWang
