import JabinWang.SkewRepresentation

/-!
# A weighted integration by parts formula for a skew velocity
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

theorem Potential.top_comp (A : Potential d) (hx : Measurable X) (j k : Fin d) :
    MemLp (fun z => A.coeff j k (X z)) ∞ μ :=
  memLp_top_of_bound ((A.measurable j k).comp hx).aestronglyMeasurable
    A.size (ae_of_all _ fun z => A.bound j k (X z))

/-- The signed weight is transported to the torus along with all its
weak partials. Only the product with the actual velocity component
needs to be integrable. -/
theorem Represents.weighted (h : Represents A D e) (j : Fin d) (hx : Measurable X)
    (ha : ∀ {P : Cell d → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ z ∂μ, P (X z))
    (hb : Integrable b μ) (hH : ∀ k, Integrable (H k) μ)
    (hw : ∀ k u, PeriodicTest u →
      (∫ z, b z * cellPartial k u (X z) ∂μ) = -(∫ z, H k z * u (X z) ∂μ))
    (hi : Integrable (fun z => b z * ⟪D (X z),e j⟫) μ) :
    (∫ z, b z * ⟪D (X z),e j⟫ ∂μ) =
      -(∑ k, ∫ z, H k z * A.coeff j k (X z) ∂μ) := by
  obtain ⟨p,hp⟩ := exists_torusWeight hx ha hb
  choose G hg using fun k => exists_torusWeight hx ha (hH k)
  have hgl (k) := periodic_locallyIntegrable (hg k).periodic (hg k).integrable
  have hd (k) := (hp.partial (hg k) hx hb (hH k) (hw k)).weak_L1
    hp.periodic hp.integrable (hg k).periodic (hg k).integrable
  have hm : Measurable (fun x => ⟪D x,e j⟫) := (h.measurable.inner stronglyMeasurable_const).measurable
  obtain ⟨hj,he⟩ := hp.eval hm (fun a x => congrArg (fun u => ⟪u,e j⟫) (h.periodic a x)) hi
  rw [← he,torus_L1_parts hp.periodic hp.integrable hgl hd (A.top j)
    (h.integrable.inner_const (e j)) (h.parts j) hj]
  refine congrArg Neg.neg (sum_congr rfl fun k _ => ?_)
  simp_rw [mul_comm (A.coeff j k _)]
  exact ((hg k).eval (A.measurable j k) (A.periodic j k)
    ((hH k).mul_of_top_left (A.top_comp hx j k))).2

end Skew

end

end JabinWang
