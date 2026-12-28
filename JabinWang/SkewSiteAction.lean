import JabinWang.SkewSpatialProduct
import JabinWang.DensityImage

/-!
# Recovering a velocity component from the particle current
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

theorem site_ac (T : ℝ) (i : Fin N) {P : Cell d → Prop} (ha : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ z ∂region N d T, P (z.2 i) :=
  Measure.quasiMeasurePreserving_snd.ae
    ((measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae
      (ae_restrict_of_ae ha))

/-- The action is integrated over the law on the left and over unweighted
Lebesgue measure on the right. -/
theorem Represents.site_current (h : Represents A D e) (hq : GradientSlab q w e T)
    (hd : ParticleCurrent q D T) (hφ : MovingConfiguration φ) (i : Fin N) :
    let m := particleLaw (base N d) q T
    (∀ j, Integrable (fun z => ⟪D (z.2 i),e j⟫ * dx i j φ z) m) ∧
    (∑ j, ∫ z, ⟪D (z.2 i),e j⟫ * dx i j φ z ∂m) =
      ∑ k, ∫ z, entry A w e φ i k z ∂region N d T := by
  intro m
  have he := hq.probability.measurable
  have hn := hq.probability.nonneg_prefix le_rfl
  have hi (j : Fin d) :
      Integrable (fun z => q z.1 z.2 * ⟪D (z.2 i),e j⟫) (region N d T) :=
    (density_integrable he hn _).mp ((hd i).inner_const (e j))
  have hj (j) : Integrable (fun z => q z.1 z.2 * dx i j φ z * ⟪D (z.2 i),e j⟫)
      (region N d T) := by
    simp only [mul_right_comm _ (dx _ _ _ _) ⟪_,_⟫]
    exact (hi j).mul_of_top_left (moving_top T (dx_moving hφ i j))
  constructor
  · intro j
    apply (density_integrable he hn _).mpr
    simpa only [Function.uncurry,← mul_assoc,mul_right_comm _ ⟪_,_⟫ (dx _ _ _ _)]
      using hj j
  have hu := h.pairing (X := fun z : SpaceTime N d => z.2 i)
    (H := fun k z => ⟪w i z,e k⟫) (y := fun j => dx i j φ)
    (J := fun j k => dx i k (dx i j φ))
    (by fun_prop) (site_ac T i) hq.probability.integrable
    (fun k => (hq.data i).gradient.inner_const (e k))
    (fun j => moving_top T (dx_moving hφ i j))
    (fun j k => moving_top T (dx_moving (dx_moving hφ i j) i k))
    (dx_mixed hφ i) (fun j => site_product hq (dx_moving hφ i j) i) hj
  refine Eq.trans (sum_congr rfl fun j _ => ?_) hu
  exact (density_integral he hn _).trans (integral_congr_ae
    (ae_of_all _ fun z => by simp only [Function.uncurry]; ring))

end Skew

end

end JabinWang
