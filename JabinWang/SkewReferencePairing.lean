import JabinWang.SkewPairing
import JabinWang.SkewReferenceTangent
import JabinWang.PeriodicProductRule

/-!
# The one-particle skew action on a first-order density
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
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A A' : Potential d} {D : Cell d → E} {ψ : Cell d → ℝ} {V : Fin d → Cell d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

theorem Potential.act_integrable (A : Potential d)
    (hi : ∀ j, Integrable (V j) (torusVolume d)) (σ : ℝ) (j : Fin d) :
    Integrable (A.act σ V j) (torusVolume d) :=
  ((hi j).const_mul σ).add (integrable_finset_sum univ fun k _ =>
    (hi k).mul_of_top_right (A.top j k))

theorem Represents.cell (h : Represents A D e) (hp : TorusW11 p V)
    (hψ : PeriodicTest ψ) (hi : ∀ j, Integrable (fun x => p x * ⟪D x,e j⟫) (torusVolume d)) :
    (∑ j, ∫ x, p x * ⟪D x,e j⟫ * cellPartial j ψ x ∂torusVolume d) =
      -(∑ j, ∫ x, A.act 0 V j x * cellPartial j ψ x ∂torusVolume d) := by
  have hi' (j) : Integrable (fun x => p x * cellPartial j ψ x * ⟪D x,e j⟫) (torusVolume d) := by
    simp only [mul_right_comm _ (cellPartial _ _ _) ⟪_,_⟫]
    exact (hψ.partial j).integrable_mul_right (hi j)
  have he := h.pairing (μ := torusVolume d) (X := id) (H := V) (y := fun j => cellPartial j ψ)
    (J := fun j k => cellPartial k (cellPartial j ψ)) measurable_id
    (fun ha => ae_restrict_of_ae ha) hp.integrable hp.integrable_grad
    (fun j => (hψ.partial j).memLp ∞)
    (fun j k => ((hψ.partial j).partial k).memLp ∞)
    (fun j k => congrFun (hψ.mixed_partial j k))
    (fun j k u hu => by
      have hx := (hp.weak k).mul_test hp.integrable (hp.integrable_grad k) (hψ.partial j) u hu
      simp only [id_eq,hx,neg_neg]) hi'
  simp only [id_eq,mul_right_comm (p _) (cellPartial _ _ _) ⟪_,_⟫] at he
  have hm (j : Fin d) (_ : j ∈ univ) :
      Integrable (fun x => V j x * ∑ k, A.coeff j k x * cellPartial k ψ x) (torusVolume d) :=
    (hp.integrable_grad j).mul_of_top_left (memLp_finset_sum univ fun k _ =>
      ((hψ.partial k).memLp ∞).mul' (A.top j k))
  have hn (j : Fin d) (_ : j ∈ univ) :=
    (hψ.partial j).integrable_mul_right (A.act_integrable hp.integrable_grad 0 j)
  rw [he,← integral_finset_sum univ hm,← integral_finset_sum univ hn,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simpa only [Potential.act,zero_mul,zero_add,mul_comm (V _ _)] using
    A.transpose x (fun j => cellPartial j ψ x) (fun j => V j x)

end Skew

end

end JabinWang
