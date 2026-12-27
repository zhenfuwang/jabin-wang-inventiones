import JabinWang.TensorPartial
import JabinWang.GradientUniqueness

/-!
# Identifying weak derivatives of a product density
-/

namespace JabinWang
open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p q g f : Cell d → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {j : Fin d} {t s L : ℝ}

theorem JointGradient.product_component (h : JointGradient ρ w e s)
    (hρ : ρ s = productDensity N p) (hp : PeriodicTest p) (i : Fin N)
    (hw : Integrable (fun x => w i (s,x)) (Measure.pi fun _ => torusVolume d))
    (j : Fin d) :
    (fun x => ⟪w i (s,x), e j⟫) =ᵐ[Measure.pi fun _ => torusVolume d]
      tensorPartial p (cellPartial j p) i := by
  have hd : TorusPartial p (cellPartial j p) j := fun _ hψ => hp.parts hψ j
  refine ae_eq_of_signed_joint_tests (hw.inner_const (𝕜 := ℝ) (e j))
    (integrable_tensorPartial hp.integrable (hp.partial j).integrable i) fun φ hφ => ?_
  have ha := h i j φ hφ
  rw [hρ] at ha
  exact neg_injective (ha.symm.trans (hd.tensor hp.integrable (hp.partial j).integrable i hφ))

theorem JointGradient.product_distance {η : ℝ → (Fin N → Cell d) → ℝ}
    {v : Fin N → ℝ × (Fin N → Cell d) → E} (he : Orthonormal ℝ e)
    (h : JointGradient ρ w e s) (h' : JointGradient η v e s)
    (hρ : ρ s = productDensity N p) (hη : η s = productDensity N q)
    (hp : PeriodicTest p) (hq : PeriodicTest q) (i : Fin N)
    (hw : Integrable (fun x => w i (s,x)) (Measure.pi fun _ => torusVolume d))
    (hv : Integrable (fun x => v i (s,x)) (Measure.pi fun _ => torusVolume d))
    (j : Fin d) :
    (∫ x, |tensorPartial p (cellPartial j p) i x - tensorPartial q (cellPartial j q) i x|
      ∂Measure.pi fun _ => torusVolume d) ≤
      ∫ x, ‖w i (s,x) - v i (s,x)‖ ∂Measure.pi fun _ => torusVolume d := by
  have h1 := integrable_tensorPartial hp.integrable (hp.partial j).integrable i
  have h2 := integrable_tensorPartial hq.integrable (hq.partial j).integrable i
  refine integral_mono_ae (h1.sub h2).abs (hw.sub hv).norm ?_
  filter_upwards [h.product_component hρ hp i hw j, h'.product_component hη hq i hv j]
    with x hx hy
  change |tensorPartial p (cellPartial j p) i x - tensorPartial q (cellPartial j q) i x| ≤ _
  rw [← hx, ← hy, ← inner_sub_left, ← Real.norm_eq_abs]
  simpa only [he.norm_eq_one, mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) (w i (s, x) - v i (s, x)) (e j)

end JabinWang
