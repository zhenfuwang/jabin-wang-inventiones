import JabinWang.ExistencePrefix
import JabinWang.ExistenceQuotient

/-!
# Evaluating distributional actions on the constructed law
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {v : Population N d T} {b : SpaceTime N d → ℝ}

theorem relative_identity (hv : v.FiniteCost) (hg : Gradient v) (hs : s ≤ T)
    {i l : Fin N} (hil : i ≠ l) (j : Fin d) (hb : MovingConfiguration b) :
    RelativeCoordinate (law v s) i l j b (quotient i j b v) := by
  intro ψ hψ
  let f (z : SpaceTime N d) := ψ (z.2 i - z.2 l)
  let g (z : SpaceTime N d) := cellPartial j ψ (z.2 i - z.2 l)
  have hf : MovingConfiguration f := moving_relative i l hψ
  have hk : MovingConfiguration g := moving_relative i l (hψ.partial j)
  have hi : Integrable (fun z => v.p z * (b z * g z)) (region N d s) :=
    (v.mass.mono_measure (region_le N d hs)).mul_of_top_left
      (moving_top s (moving_mul hb hk))
  have hj : Integrable (fun z => pairing i j b v z * f z) (region N d s) :=
    (((pairing_integrand T i j hb).integrable v).mono_measure
      (region_le N d hs)).mul_of_top_left (moving_top s hf)
  rw [quotient_integral hv hs i j b f, integral_law, ← add_eq_zero_iff_eq_neg,
    ← integral_add hi hj]
  refine Eq.trans (integral_congr_ae ?_) (hg.prefix hs i j (moving_mul hb hf))
  refine ae_of_all _ fun z => ?_
  have he : dx i j f z = g z := dx_relative hil j hψ z
  simp only [pairing, dx_mul hb hf, he]
  ring

theorem particle_action (hv : v.FiniteCost) (hg : Gradient v) (hs : s ≤ T)
    {κ : KernelDistribution d} {W U B} (h : KernelSplit κ W U B)
    (i : Fin N) (a : Fin d) (hb : MovingConfiguration b) :
    particleAction (law v s) κ a i b =
      (∫ z, v.p z * (b z * particleRow (U a) i z) ∂region N d s) -
      ∑ j, ∫ z, pairing i j b v z * particleRow (W a j) i z ∂region N d s := by
  rw [h.particleAction_eq (law_ac v s) a i (integrable_law_top v hs (moving_top s hb))
    (fun j => quotient_integrable hv hs i j hb) (fun _ hil j => relative_identity hv hg hs hil j hb)]
  simp_rw [quotient_integral hv hs, integral_law]

theorem divergence_action (hv : v.FiniteCost) (hg : Gradient v) (hs : s ≤ T)
    {κ : KernelDistribution d} {W U B} (h : KernelSplit κ W U B) (i : Fin N) :
    particleAction (law v s) (kernelDiv κ) () i (fun _ => 1) =
      -(∑ j, ∫ z, v.w (i,j) z * particleRow (U j) i z ∂region N d s) := by
  have hb : MovingConfiguration (fun _ : SpaceTime N d => (1 : ℝ)) :=
    ⟨contDiff_const, fun _ _ _ => rfl⟩
  rw [h.divAction_eq (law_ac v s) i (integrable_law_top v hs (moving_top s hb))
    (fun j => quotient_integrable hv hs i j hb) (fun _ hil j => relative_identity hv hg hs hil j hb)]
  simp_rw [quotient_integral hv hs]
  simp [pairing, dx, jointPartial]

end JabinWang.Existence
