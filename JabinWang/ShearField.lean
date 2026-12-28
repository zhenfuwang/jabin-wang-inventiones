import JabinWang.CoordinatePrimitive
import JabinWang.PairTestLaw
import JabinWang.DivergenceSize

/-!
# Divergence of a shear with an integrable transverse profile
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

def transverse (x : Cell (m+1)) : Cell m := fun j => x j.succ

theorem transverse_preserving (m : ℕ) :
    MeasurePreserving transverse (torusVolume (m+1)) (torusVolume m) := by
  letI : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  rw [torusVolume,torusVolume,volume_pi,volume_pi,Measure.restrict_pi_pi,
    Measure.restrict_pi_pi]
  exact measurePreserving_projection (volume.restrict (Ico (0 : ℝ) 1)) (Fin.succEmb m)

theorem transverse_insert (t : ℝ) (y : Cell m) :
    transverse ((0 : Fin (m+1)).insertNth (α := fun _ => ℝ) t y) = y := by
  ext j
  exact Fin.insertNth_apply_succAbove _ _ _ _

theorem action {g : Cell m → ℝ} (hi : Integrable g (torusVolume m))
    {φ : Cell (m+1) → ℝ} (hφ : PeriodicTest φ) :
    Integrable (fun x => g (transverse x) * cellPartial 0 φ x) (torusVolume _) ∧
      (∫ x, g (transverse x) * cellPartial 0 φ x ∂torusVolume _) = 0 := by
  have hc := (hφ.partial 0).integrable_mul_right
    ((transverse_preserving m).integrable_comp_of_integrable hi)
  simp only [Function.comp_apply] at hc
  refine ⟨hc,?_⟩
  rw [torus_integral_coord hc 0]
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (integral_zero _ _)
  obtain ⟨hd,hg,he⟩ := hφ.coord_line 0 y
  simp only [transverse_insert,integral_const_mul,restrict_Ico_eq_restrict_Ioc]
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hg.intervalIntegrable _ _),he,sub_self,mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

def field (e : Fin (m+1) → E) (g : Cell m → ℝ) (x : Cell (m+1)) :=
  g (transverse x) • e 0

theorem norm_field (he : Orthonormal ℝ e) (g : Cell m → ℝ) (x : Cell (m+1)) :
    ‖field e g x‖ = ‖g (transverse x)‖ := by
  rw [field,norm_smul,he.norm_eq_one,mul_one]

theorem divergence (he : Orthonormal ℝ e) (hg : Measurable g)
    (hp : ∀ z : Fin m → ℤ, Function.Periodic g (fun j => (z j : ℝ)))
    (hi : Integrable g (torusVolume m)) :
    BoundedDivergence (field e g) 0 e := by
  refine ⟨(hg.comp (transverse_preserving m).measurable).stronglyMeasurable.smul
    stronglyMeasurable_const,?_,measurable_const,fun _ _ => rfl,MemLp.zero,?_⟩
  · intro z x
    exact congrArg (· • e 0) (hp (fun j => z j.succ) (transverse x))
  · intro φ hφ
    simpa [field,real_inner_smul_left,orthonormal_iff_ite.mp he] using action hi hφ

end

end Shear

end JabinWang
