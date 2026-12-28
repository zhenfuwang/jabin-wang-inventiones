import JabinWang.SkewPairing
import JabinWang.ExistenceMultiplier

/-!
# Product differentiation at one particle site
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
  {t s T σ τ c B C R G h : ℝ} {p : Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A A' : Potential d} {D : Cell d → E} {φ ψ : SpaceTime N d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

open Existence (moving_mul dx_mul moving_site dx_site)

theorem dx_mixed (hφ : MovingConfiguration φ) (i : Fin N) (j k : Fin d) (z : SpaceTime N d) :
    dx i k (dx i j φ) z = dx i j (dx i k φ) z := by
  have ht := hφ.slice z.1
  have hh := congrFun ((joint_update ht z.2 i).mixed_partial j k) (z.2 i)
  simp_rw [funext (joint_update_partial ht z.2 i j), funext (joint_update_partial ht z.2 i k),
    joint_update_partial (partial_joint ht i j), joint_update_partial (partial_joint ht i k),
    Function.update_eq_self] at hh
  exact hh

theorem slab_parts (hq : GradientSlab q w e T) (hφ : MovingConfiguration φ)
    (i : Fin N) (k : Fin d) :
    (∫ z, q z.1 z.2 * dx i k φ z ∂region N d T) =
      -(∫ z, ⟪w i z,e k⟫ * φ z ∂region N d T) := by
  have hi : Integrable (fun z => q z.1 z.2 * dx i k φ z) (region N d T) :=
    hq.probability.integrable.mul_of_top_left (moving_top T (dx_moving hφ i k))
  have hj : Integrable (fun z => ⟪w i z,e k⟫ * φ z) (region N d T) :=
    ((hq.data i).gradient.inner_const (e k)).mul_of_top_left (moving_top T hφ)
  rw [integral_prod _ hi,integral_prod _ hj,← integral_neg]
  apply integral_congr_ae
  have hh := hq.slices
  rw [← restrict_Ioc_eq_restrict_Icc] at hh
  filter_upwards [hh] with s hs
  exact hs i k _ (hφ.slice s)

theorem site_product (hq : GradientSlab q w e T) (hφ : MovingConfiguration φ) (i : Fin N)
    (k : Fin d) (u : Cell d → ℝ) (hu : PeriodicTest u) :
    (∫ z, q z.1 z.2 * φ z * cellPartial k u (z.2 i) ∂region N d T) =
      -(∫ z, (⟪w i z,e k⟫ * φ z + q z.1 z.2 * dx i k φ z) * u (z.2 i) ∂region N d T) := by
  have hm := moving_site i hu
  have hi : Integrable (fun z => q z.1 z.2 * φ z * cellPartial k u (z.2 i)) (region N d T) :=
    (hq.probability.integrable.mul_of_top_left (moving_top T hφ)).mul_of_top_left
      (moving_top T (moving_site i (hu.partial k)))
  have hj : Integrable (fun z => q z.1 z.2 * dx i k φ z * u (z.2 i)) (region N d T) :=
    (hq.probability.integrable.mul_of_top_left (moving_top T (dx_moving hφ i k))).mul_of_top_left
      (moving_top T hm)
  have hl : Integrable (fun z => ⟪w i z,e k⟫ * φ z * u (z.2 i)) (region N d T) :=
    (((hq.data i).gradient.inner_const (e k)).mul_of_top_left (moving_top T hφ)).mul_of_top_left
      (moving_top T hm)
  have h := slab_parts hq (moving_mul hφ hm) i k
  simp only [dx_mul hφ hm,dx_site i k hu,mul_add,← mul_assoc,integral_add hi hj] at h
  simp only [add_mul,integral_add hl hj]
  linarith only [h]

end Skew

end

end JabinWang
