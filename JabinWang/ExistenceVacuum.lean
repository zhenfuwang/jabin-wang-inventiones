import JabinWang.ExistenceControl
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Weak limits and the vacuum condition

The limit of every gradient component vanishes on the zero set
of the limiting density. No positive lower bound survives the limit.
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*} {U : Ultrafilter ι} {u : ι → Trial μ J} {B : ℝ}

theorem Weak.on_set {l : Filter ι} {p : ι → Ω → ℝ} {q : Ω → ℝ}
    (hw : Weak μ l p q) {S : Set Ω} (hS : MeasurableSet S) :
    Tendsto (fun i => ∫ x in S, p i x ∂μ) l (𝓝 (∫ x in S, q x ∂μ)) := by
  let φ := S.indicator (fun _ => (1 : ℝ))
  have hf : MemLp φ ∞ μ := memLp_top_of_bound
    (measurable_const.indicator hS).aestronglyMeasurable 1
    (ae_of_all _ fun x => by by_cases hx : x ∈ S <;> simp [φ, hx])
  have he (f : Ω → ℝ) : (∫ x, f x * φ x ∂μ) = ∫ x in S, f x ∂μ := by
    rw [← integral_indicator hS]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ S <;> simp [φ, hx])
  simpa only [he] using hw φ hf

theorem Control.vacuum (h : Control U u B) {q : State μ J}
    (hc : Converges μ U (fun i => (u i).toState) q) (j : J) :
    ∀ᵐ x ∂μ, q.p x = 0 → q.w j x = 0 := by
  let S := {x | q.p x = 0}
  have hs : MeasurableSet S := measurableSet_eq_fun q.measurable measurable_const
  have hz : q.w j =ᵐ[μ.restrict S] 0 := by
    apply (q.current j).integrableOn.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro T ht _
    rw [Measure.restrict_restrict ht]
    have hm := ht.inter hs
    have hp : (∫ x in T ∩ S, q.p x ∂μ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun _ hx => hx.2
    have hb (R : ℝ) (hR : 0 ≤ R) : |∫ x in T ∩ S, q.w j x ∂μ| * R ≤ B := by
      have hlim := ((hc.field j).on_set hm).abs.mul_const R
      have hh := (tendsto_const_nhds (x := B)).add ((hc.density.on_set hm).mul_const (R ^ 2))
      rw [hp, zero_mul, add_zero] at hh
      refine le_of_tendsto_of_tendsto hlim hh ?_
      filter_upwards [h.action j] with i hi
      have he : |∫ x in T ∩ S, (u i).w j x ∂μ| ≤ ∫ x in T ∩ S, |(u i).w j x| ∂μ :=
        abs_integral_le_integral_abs
      exact (mul_le_mul_of_nonneg_right he hR).trans
        (((u i).field_bound _ j R hR).trans (add_le_add hi le_rfl))
    by_contra hne
    have hpos := abs_pos.mpr hne
    have ha := hb ((B + 1) / |∫ x in T ∩ S, q.w j x ∂μ|)
      (div_nonneg (by linarith [h.nonneg]) hpos.le)
    rw [mul_div_cancel₀ _ hpos.ne'] at ha
    linarith
  exact ae_imp_of_ae_restrict hz

theorem Control.compact [IsFiniteMeasure μ] (h : Control U u B) :
    ∃ q : State μ J, Converges μ U (fun i => (u i).toState) q := by
  obtain ⟨p, hm, hp, hi, hw⟩ := weak_nonnegative
    (fun i => (u i).nonneg) (fun i => (u i).measurable) (fun i => (u i).mass)
    h.mass h.small_density
  choose g hg hgi hgw using fun j => weak_signed
    (fun i => (u i).field j) (fun i => (u i).current j) (h.field_mass j) (h.small_field j)
  exact ⟨⟨p, g, hp, hm, hg, hi, hgi⟩, hw, hgw⟩

end JabinWang.Existence
