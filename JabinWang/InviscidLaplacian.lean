import JabinWang.InviscidScore
import JabinWang.TorusClip
import JabinWang.TorusWeight

/-!
# Testing an integrable weak Laplacian against a particle marginal

The marginal and its gradient are signed weighted images of the
particle density and its coordinate derivatives. Truncation in the
torus integration-by-parts theorem permits an L¹ divergence when the
product against the actual marginal is integrable.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {s : ℝ}

structure CellDivergence (v : Fin d → Cell d → ℝ) (k : Cell d → ℝ) : Prop where
  vector : ∀ j, Measurable (v j)
  scalar : Measurable k
  bounded : ∀ j, MemLp (v j) ∞ (torusVolume d)
  integrable : Integrable k (torusVolume d)
  parts : ∀ φ, PeriodicTest φ → (∫ x, k x * φ x ∂torusVolume d) =
    -(∑ j, ∫ x, v j x * cellPartial j φ x ∂torusVolume d)

variable {v : Fin d → Cell d → ℝ} {k p : Cell d → ℝ} {G : Fin d → Cell d → ℝ}

theorem CellDivergence.parts_w11 (h : CellDivergence v k) (hp : TorusW11 p G)
    (hi : Integrable (fun x => p x * k x) (torusVolume d)) :
    (∫ x, p x * k x ∂torusVolume d) = -(∑ j, ∫ x, v j x * G j x ∂torusVolume d) := by
  exact torus_L1_parts hp.periodic hp.integrable hp.local_grad
    (fun j => (hp.weak j).weak_L1 hp.periodic hp.integrable (hp.periodic_grad j)
      (hp.integrable_grad j)) h.bounded h.integrable h.parts hi

private theorem image_eval {i : Fin N} {b : (Fin N → Cell d) → ℝ}
    (h : TorusWeight (jointVolume N d) (fun x => x i) b p) (hm : Measurable k)
    (hi : Integrable (fun x => b x * k (x i)) (jointVolume N d)) :
    Integrable (fun y => p y * k y) (torusVolume d) ∧
    (∫ y, p y * k y ∂torusVolume d) = ∫ x, b x * k (x i) ∂jointVolume N d := by
  have he : (fun x : Fin N → Cell d => b x * k (fracCell (x i))) =ᵐ[jointVolume N d]
      fun x => b x * k (x i) := by
    filter_upwards [(measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae
      fracCell_ae] with x hx
    rw [hx]
  obtain ⟨ha, hb⟩ := h.pair hm (hi.congr he.symm)
  exact ⟨ha, hb.trans (integral_congr_ae he)⟩

private theorem eval_partial {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ)
    (i : Fin N) (j : Fin d) (x : Fin N → Cell d) :
    fderiv ℝ (fun y : Fin N → Cell d => ψ (y i)) x (Pi.single i (Pi.single j 1)) =
      cellPartial j ψ (x i) := by
  have hder : fderiv ℝ (fun y : Fin N → Cell d => ψ (y i)) x =
      (fderiv ℝ ψ (x i)).comp (ContinuousLinearMap.proj i) :=
    ((hψ.1.differentiable (by simp) (x i)).hasFDerivAt.comp x
      (hasFDerivAt_apply (𝕜 := ℝ) i x)).fderiv
  rw [hder, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
  rfl

theorem CellDivergence.marginal (h : CellDivergence v k) (i : Fin N)
    (hj : JointGradient ρ w e s) (hr : Integrable (ρ s) (jointVolume N d))
    (hw : ∀ j, Integrable (fun x => ⟪w i (s, x), e j⟫) (jointVolume N d))
    (hi : Integrable (fun x => ρ s x * k (x i)) (jointVolume N d)) :
    (∫ x, ρ s x * k (x i) ∂jointVolume N d) =
      -(∑ j, ∫ x, ⟪w i (s, x), e j⟫ * v j (x i) ∂jointVolume N d) := by
  have hm : Measurable (fun x : Fin N → Cell d => x i) := measurable_pi_apply i
  have he := (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving
  have ha {P : Cell d → Prop} (hh : ∀ᵐ x ∂volume, P x) : ∀ᵐ x ∂jointVolume N d, P (x i) :=
    he.ae (ae_restrict_of_ae hh)
  obtain ⟨p, hp⟩ := exists_torusWeight hm ha hr
  choose G hG using fun j => exists_torusWeight hm ha (hw j)
  have hd : TorusW11 p G := by
    refine ⟨hp.periodic, hp.integrable, fun j => (hG j).periodic,
      fun j => (hG j).integrable, fun j => hp.partial (hG j) hm hr (hw j) ?_⟩
    intro ψ hψ
    simpa only [eval_partial hψ i j] using hj i j _ (hψ.configuration i)
  obtain ⟨hk, heq⟩ := image_eval hp h.scalar hi
  rw [← heq, h.parts_w11 hd hk]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hv := (h.bounded j).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i)
  refine Eq.trans ?_ (image_eval (hG j) (h.vector j) ((hw j).mul_of_top_left hv)).2
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

end JabinWang.Inviscid
