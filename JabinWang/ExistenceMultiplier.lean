import JabinWang.ExistenceRelative
import JabinWang.FieldMultiplier
import JabinWang.ConfigurationActions

/-!
# External actions on the finite-cost domain
-/

namespace JabinWang
namespace Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T s : ℝ}
  {v : Population N d T} {b : SpaceTime N d → ℝ}

theorem moving_site (i : Fin N) {g : Cell d → ℝ} (h : PeriodicTest g) :
    MovingConfiguration (fun z : SpaceTime N d => g (z.2 i)) :=
  static (h.configuration i)

theorem dx_site (i : Fin N) (j : Fin d) {g : Cell d → ℝ} (h : PeriodicTest g)
    (z : SpaceTime N d) :
    dx i j (fun z => g (z.2 i)) z = cellPartial j g (z.2 i) := by
  have he := joint_update_partial (h.configuration i) z.2 i j (z.2 i)
  simpa only [Function.update_self,Function.update_eq_self] using he.symm

/-- Product differentiation on the law, with zero score on the vacuum. -/
theorem site_identity (hv : v.FiniteCost) (hg : Gradient v) (hs : s ≤ T)
    (i : Fin N) (j : Fin d) (hb : MovingConfiguration b) (ψ : Cell d → ℝ)
    (hψ : PeriodicTest ψ) :
    (∫ z, b z * cellPartial j ψ (z.2 i) ∂law v s) =
      -(∫ z, quotient i j b v z * ψ (z.2 i) ∂law v s) := by
  let f (z : SpaceTime N d) := ψ (z.2 i)
  let g (z : SpaceTime N d) := cellPartial j ψ (z.2 i)
  have hf : MovingConfiguration f := moving_site i hψ
  have hk : MovingConfiguration g := moving_site i (hψ.partial j)
  have hi : Integrable (fun z => v.p z * (b z * g z)) (region N d s) :=
    (v.mass.mono_measure (region_le N d hs)).mul_of_top_left
      (moving_top s (moving_mul hb hk))
  have hj : Integrable (fun z => pairing i j b v z * f z) (region N d s) :=
    (((pairing_integrand T i j hb).integrable v).mono_measure
      (region_le N d hs)).mul_of_top_left (moving_top s hf)
  rw [quotient_integral hv hs i j b f,integral_law,← add_eq_zero_iff_eq_neg,
    ← integral_add hi hj]
  refine Eq.trans (integral_congr_ae ?_) (hg.prefix hs i j (moving_mul hb hf))
  refine ae_of_all _ fun z => ?_
  have he : dx i j f z = g z := dx_site i j hψ z
  simp only [pairing,dx_mul hb hf,he]
  ring

theorem site_ac (v : Population N d T) (s : ℝ) (i : Fin N)
    {P : Cell d → Prop} (ha : ∀ᵐ x ∂volume, P x) : ∀ᵐ z ∂law v s, P (z.2 i) :=
  (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae
    ((measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae
      (ae_restrict_of_ae ha)))

theorem finite_law (v : Population N d T) (hs : s ≤ T) : IsFiniteMeasure (law v s) :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
    ((integrable_law v s).mpr (by simpa using v.mass.mono_measure (region_le N d hs)))

variable {k : Cell d → ℝ} (hv : v.FiniteCost) (hg : Gradient v) (hs : s ≤ T)
    (hm : Measurable k) (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun i => (a i : ℝ)))
    (hk : TorusMultiplier k)

include hv hg hs hm hp hk

/-- No bound on the density and no second moment of the drift is used. -/
theorem site_integrable (i : Fin N) : Integrable (fun z => k (z.2 i)) (law v s) := by
  haveI := finite_law v hs
  have hb : MovingConfiguration (fun _ : SpaceTime N d => (1 : ℝ)) :=
    ⟨contDiff_const,fun _ _ _ => rfl⟩
  exact hk.absolutePotential.integrable hm hk.integrable hp (by fun_prop) (site_ac v s i)
    (fun j => quotient_integrable hv hs i j hb) (fun j => site_identity hv hg hs i j hb)

theorem site_weighted (i : Fin N) (hb : MovingConfiguration b) :
    Integrable (fun z => v.p z * (b z * k (z.2 i))) (region N d s) := by
  have hi := (integrable_law v s).mp (site_integrable hv hg hs hm hp hk i)
  simp only [mul_comm (b _) (k _),← mul_assoc]
  exact hi.mul_of_top_left (moving_top s hb)

theorem site_action (i : Fin N) (hb : MovingConfiguration b) :
    (∫ z, v.p z * (b z * k (z.2 i)) ∂region N d s) =
      (∫ z, v.p z * b z ∂region N d s) * (∫ x, k x ∂torusVolume d) -
      ∑ j, ∫ z, pairing i j b v z * hk.field j (z.2 i) ∂region N d s := by
  have hi := (integrable_law v s).mpr (site_weighted hv hg hs hm hp hk i hb)
  have he := hk.weighted hm hp (X := fun z : SpaceTime N d => z.2 i) (by fun_prop)
    (site_ac v s i) (integrable_law_top v hs (moving_top s hb))
    (fun j => quotient_integrable hv hs i j hb) (fun j => site_identity hv hg hs i j hb) hi
  simp_rw [quotient_integral hv hs,integral_law] at he
  exact he

end Existence

end JabinWang
