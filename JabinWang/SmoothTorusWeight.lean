import JabinWang.AbsolutePotential

/-!
# Smoothing the weighted image of a position map
-/

namespace JabinWang

open MeasureTheory Real Filter Set Finset
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Cell d} {b H : Ω → ℝ} {p g f k : Cell d → ℝ} {C : ℝ}

namespace TorusWeight

theorem smooth_test (h : TorusWeight μ X b p) (n : ℕ) :
    PeriodicTest (smoothSeq volume p n) :=
  ⟨smoothSeq_smooth (periodic_locallyIntegrable h.periodic h.integrable) n,
    fun a => smoothSeq_periodic (h.periodic a) n⟩

theorem smooth_value (h : TorusWeight μ X b p) (hx : Measurable X) (hb : Integrable b μ)
    (n : ℕ) (x : Cell d) :
    smoothSeq volume p n x = ∫ z, b z * torusMollifier d n (X z - x) ∂μ := by
  rw [smoothSeq_eq_torus h.integrable h.periodic]
  simpa only [sub_eq_add_neg] using h.test hx hb ((torusMollifier_test d n).shift (-x))

theorem smooth_nonneg (h : TorusWeight μ X b p) (hx : Measurable X) (hb : Integrable b μ)
    (hn : ∀ z, 0 ≤ b z) (n : ℕ) (x : Cell d) :
    0 ≤ smoothSeq volume p n x := by
  rw [h.smooth_value hx hb n x]
  exact integral_nonneg fun z => mul_nonneg (hn z) (tsum_nonneg fun _ =>
    (smallBump (Cell d) n).nonneg_normed _)

theorem smooth_mass (h : TorusWeight μ X b p) (hx : Measurable X) (hb : Integrable b μ)
    (n : ℕ) : (∫ y, smoothSeq volume p n y ∂torusVolume d) = ∫ z, b z ∂μ := by
  have hs : PeriodicTest (fun _ : Cell d => (1:ℝ)) := ⟨contDiff_const,fun _ _ => rfl⟩
  have he (y : Cell d) : smoothSeq volume (fun _ => (1:ℝ)) n y = 1 := by
    have hu := smoothSeq_bound (μ := volume) (f := fun _ : Cell d => (1:ℝ))
      (C := 1) (fun _ => (norm_one).le) n y
    exact le_antisymm ((le_abs_self _).trans hu)
      (le_smoothSeq continuous_const.locallyIntegrable (fun _ => le_rfl) n y)
  have hu := smoothSeq_torus_swap h.integrable h.periodic hs.integrable hs.2 n
  simp only [he,mul_one,one_mul] at hu
  exact hu.symm.trans (by simpa only [mul_one] using h.test hx hb hs)

theorem smooth_partial (h : TorusWeight μ X b p) (hg : TorusWeight μ X H g)
    (hx : Measurable X) (hb : Integrable b μ) (hh : Integrable H μ) {j : Fin d}
    (hw : ∀ ψ, PeriodicTest ψ →
      (∫ z, b z * cellPartial j ψ (X z) ∂μ) = -(∫ z, H z * ψ (X z) ∂μ))
    (n : ℕ) (y : Cell d) :
    cellPartial j (smoothSeq volume p n) y = smoothSeq volume g n y :=
  ((h.partial hg hx hb hh hw).weak_L1 h.periodic h.integrable hg.periodic hg.integrable).smoothSeq
    (periodic_locallyIntegrable h.periodic h.integrable) n y

end TorusWeight

end JabinWang
