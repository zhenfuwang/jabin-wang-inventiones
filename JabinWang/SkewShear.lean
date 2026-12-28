import JabinWang.SkewPlane
import JabinWang.SkewOrdinary
import JabinWang.CoordinatePrimitive
import JabinWang.CoordinateAverage

/-!
# Centered integrable coordinate shears as skew velocities
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G : ℝ} {p : Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℝ → ℝ} {i j : Fin d}

variable {A A' : Potential d} {D : Cell d → E} {ψ : Cell d → ℝ} {V : Fin d → Cell d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

def centeredShear (u : ℝ → ℝ) (e : Fin d → E) (i j : Fin d) (x : Cell d) :=
  circleCentered u (x j) • e i

theorem centeredShear_absolute (he : Orthonormal ℝ e) (i j : Fin d)
    (hi : Integrable u (volume.restrict (Ico 0 1))) :
    AbsolutePotential (fun x => ‖centeredShear u e i j x‖) := by
  simp only [centeredShear,norm_smul,he.norm_eq_one,mul_one,Real.norm_eq_abs]
  exact (coordinate_multiplier (circleCentered_integrable hi) j).absolute.absolutePotential

/-- The coefficient has entries only in the (i,j) plane. The uniform size of
the chosen matrix is at most the L¹ norm of the shear profile. -/
theorem centeredShear_represents (he : Orthonormal ℝ e) (hij : i ≠ j) (hm : Measurable u)
    (hp : ∀ n : ℤ, Function.Periodic u (n : ℝ))
    (hi : Integrable u (volume.restrict (Ico 0 1))) :
    ∃ A : Potential d, A.size ≤ (∫ z in Ico (0 : ℝ) 1, ‖u z‖) ∧
      Represents A (centeredShear u e i j) e := by
  let v := fun x : Cell d => circlePrimitive u (x j)
  obtain ⟨hv,C,hC⟩ := circlePrimitive_bounded hi
  have ht : MemLp v ∞ (torusVolume d) :=
    memLp_top_of_bound (hv.comp (measurable_pi_apply j)).aestronglyMeasurable
      C (ae_of_all _ fun x => hC (x j))
  have hb (k l) : ∀ᵐ x ∂torusVolume d, |plane i j v k l x| ≤ ∫ z in Ico (0 : ℝ) 1, ‖u z‖ :=
    ae_of_all _ fun x => (plane_bound i j k l v x).trans (circlePrimitive_norm hi (x j))
  obtain ⟨A,hR,_,hA⟩ := Potential.of_bound (integral_nonneg fun _ => norm_nonneg _)
    (fun k l => (plane_top i j ht k l).aemeasurable) hb (plane_skew i j v)
  refine ⟨A,hR.le,⟨?_,?_,?_,?_⟩⟩
  · exact ((hm.sub measurable_const).comp (measurable_pi_apply j)).stronglyMeasurable.smul
      stronglyMeasurable_const
  · intro a x
    simp only [centeredShear,circleCentered,Pi.add_apply,hp (a j) (x j)]
  · exact (integrable_coordinate (circleCentered_integrable hi) j).smul_const _
  intro k ψ hψ
  rw [hA,plane_kernel hij]
  by_cases hk : k = i
  · subst k
    simp only [centeredShear,real_inner_smul_left,orthonormal_iff_ite.mp he,if_true,mul_one]
    exact coordinate_parts hi j hψ
  have ht' : Integrable (circlePrimitive u) (volume.restrict (Ico 0 1)) :=
    Integrable.of_bound hv.aestronglyMeasurable C (ae_of_all _ hC)
  simp only [centeredShear,real_inner_smul_left,orthonormal_iff_ite.mp he,
    if_neg (Ne.symm hk),if_neg hk,mul_zero,zero_mul,integral_zero]
  split
  · exact (coordinate_transverse ht' hij.symm hψ).symm
  rfl

end Skew

end

end JabinWang
