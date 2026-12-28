import JabinWang.SkewWeighted
import JabinWang.SkewContraction

/-!
# From the weak matrix pairing to an ordinary transport term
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

/-- Simultaneous product rules for a density times the components of a
test gradient. The formulation works on the torus or on a particle slab. -/
theorem Represents.pairing (h : Represents A D e) (hx : Measurable X)
    (ha : ∀ {P : Cell d → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ z ∂μ, P (X z))
    (hb : Integrable b μ) (hH : ∀ k, Integrable (H k) μ)
    (hy : ∀ j, MemLp (y j) ∞ μ) (hJ : ∀ j k, MemLp (J j k) ∞ μ)
    (hs : ∀ j k z, J j k z = J k j z)
    (hw : ∀ j k u, PeriodicTest u →
      (∫ z, b z * y j z * cellPartial k u (X z) ∂μ) =
        -(∫ z, (H k z * y j z + b z * J j k z) * u (X z) ∂μ))
    (hi : ∀ j, Integrable (fun z => b z * y j z * ⟪D (X z),e j⟫) μ) :
    (∑ j, ∫ z, b z * y j z * ⟪D (X z),e j⟫ ∂μ) =
      ∑ k, ∫ z, H k z * (∑ j, A.coeff k j (X z) * y j z) ∂μ := by
  let G j k z := H k z * y j z + b z * J j k z
  have hg (j k) : Integrable (G j k) μ :=
    ((hH k).mul_of_top_left (hy j)).add (hb.mul_of_top_left (hJ j k))
  have hm (j k) (_ : k ∈ univ) :
      Integrable (fun z => G j k z * A.coeff j k (X z)) μ :=
    (hg j k).mul_of_top_left (A.top_comp hx j k)
  have hn (k) (_ : k ∈ univ) :
      Integrable (fun z => H k z * (∑ j, A.coeff k j (X z) * y j z)) μ :=
    (hH k).mul_of_top_left (memLp_finset_sum univ fun j _ =>
      (hy j).mul' (A.top_comp hx k j))
  have he (j) := h.weighted j hx ha (hb.mul_of_top_left (hy j))
    (hg j) (hw j) (hi j)
  simp only [Pi.mul_apply] at he
  rw [← integral_finset_sum univ hn]
  have hl (j) (_ : j ∈ univ) := integrable_finset_sum univ (hm j)
  simp_rw [he,← integral_finset_sum univ (hm _)]
  rw [sum_neg_distrib,← integral_finset_sum univ hl,← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun z =>
    A.contraction (X z) (b z) (fun k => H k z) (fun j => y j z)
      (fun j k => J j k z) (fun j k => hs j k z))

end Skew

end

end JabinWang
