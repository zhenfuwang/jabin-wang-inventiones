import JabinWang.InviscidLawGrowth
import JabinWang.InviscidSlopeSup
import JabinWang.InviscidSlopeLimit
import JabinWang.PeriodicLpGrowth

/-!
# From slice-wise slope growth to a space-time exponential moment

No measurable selection of the witnesses in the slope estimate is
needed. A single measurable supremum is bounded by any witness on
each good slice. Positivity transfers its moments to Haar measure.
-/

namespace JabinWang.Inviscid
open MeasureTheory FirstOrder
open scoped ENNReal

variable {d : ℕ} {r : ℝ → Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {B c : ℝ}

noncomputable def slopeSize (g : ℝ → Fin d → Cell d → ℝ) (z : ℝ × Cell d) :=
  (upperSlope (g z.1) z.2).toReal

theorem SlopeGrowth.canonical {μ : Measure (Cell d)} {s : Fin d → Cell d → ℝ}
    (h : SlopeGrowth μ s B) (hm : Measurable (upperSlope s)) :
    (∀ᵐ x ∂μ, upperSlope s x ≠ ∞) ∧
      LpGrowth μ (fun x => |(upperSlope s x).toReal|) B := by
  obtain ⟨v,hv,hs,hb⟩ := h
  constructor
  · exact hs.mono fun x hx => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upperSlope_le (hv x) hx)
  apply hb.of_domination (continuous_abs.measurable.comp hm.ennreal_toReal)
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs, Function.comp_apply, abs_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (upperSlope_le (hv x) hx)).trans_eq
    (ENNReal.toReal_ofReal (hv x))

theorem upperSlope_finite {s : Fin d → Cell d → ℝ}
    (hp : ∀ j, ∀ b : Fin d → ℤ, Function.Periodic (s j) (fun k => (b k : ℝ)))
    (he : ∀ᵐ x ∂torusVolume d, upperSlope s x ≠ ∞) : ∀ᵐ x ∂volume, upperSlope s x ≠ ∞ := by
  let v := fun x => if upperSlope s x = ∞ then (1 : ℝ) else 0
  have hv (b : Fin d → ℤ) : Function.Periodic v (fun k => (b k : ℝ)) := by
    intro x
    simp only [v, upperSlope_periodic hp b x]
  have hh : ∀ᵐ x ∂volume, v x = 0 :=
    periodic_ae_of_cell (p := (· = 0)) hv (he.mono fun _ hx => if_neg hx)
  simpa only [v, ite_eq_right_iff, one_ne_zero, imp_false] using hh

theorem SlopeGrowth.on_volume {v : Cell d → ℝ} {s : Fin d → Cell d → ℝ}
    (h : SlopeGrowth (law v) s B) (hm : Measurable (upperSlope s))
    (hp : ∀ j, ∀ b : Fin d → ℤ, Function.Periodic (s j) (fun k => (b k : ℝ)))
    (hc : 0 < c) (hv : ∀ x, c ≤ v x) :
    (∀ᵐ x ∂volume, upperSlope s x ≠ ∞) ∧
      LpGrowth (torusVolume d) (fun x => |(upperSlope s x).toReal|) (max 1 (1/c) * B) := by
  obtain ⟨hfin,hlp⟩ := h.canonical hm
  have hu := volume_le_law hc hv
  exact ⟨upperSlope_finite hp ((Measure.absolutelyContinuous_of_le_smul hu).ae_le hfin),
    hlp.of_measure_bound (le_max_left _ _) hu⟩

theorem slopeSize_control (hm : Measurable (fun z : ℝ × Cell d => upperSlope (g z.1) z.2))
    (hp : ∀ q j, ∀ b : Fin d → ℤ, Function.Periodic (g q j) (fun k => (b k : ℝ)))
    (hcont : ∀ᵐ q ∂volume, ∀ j, Continuous (g q j))
    (hfin : ∀ᵐ q ∂volume, ∀ᵐ x ∂volume, upperSlope (g q) x ≠ ∞) :
    SlopeControl g (slopeSize g) := by
  have hm' : MeasurableSet {z : ℝ × Cell d | upperSlope (g z.1) z.2 ≠ ∞} :=
    (hm (measurableSet_singleton ∞)).compl
  have he : ∀ᵐ z ∂cellTimeVolume d, upperSlope (g z.1) z.2 ≠ ∞ :=
    (Measure.ae_prod_iff_ae_ae hm').mpr hfin
  filter_upwards [he, Measure.quasiMeasurePreserving_fst.ae hcont] with z hz hq
  exact ⟨ENNReal.toReal_nonneg, upperSlope_bound (s := g z.1) (hp z.1) hq hz⟩

theorem slopeSize_periodic (hp : ∀ q j, ∀ b : Fin d → ℤ,
    Function.Periodic (g q j) (fun k => (b k : ℝ))) : SpacePeriodic (slopeSize g) := by
  intro b z
  change (upperSlope (g (z.1+0)) (z.2 + fun k => (b k : ℝ))).toReal =
    (upperSlope (g z.1) z.2).toReal
  rw [add_zero, upperSlope_periodic (hp z.1) b z.2]

theorem slopeSize_measurable (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2)) :
    Measurable (slopeSize g) :=
  (upperSlope_measurable (g := g) hg).ennreal_toReal

theorem slopeSize_moment (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2))
    (hp : ∀ q j, ∀ b : Fin d → ℤ, Function.Periodic (g q j) (fun k => (b k : ℝ)))
    (hcont : ∀ᵐ q ∂volume, ∀ j, Continuous (g q j))
    (hB : 0 ≤ B) (hc : 0 < c) (hr : ∀ q x, c ≤ r q x)
    (hs : ∀ᵐ q ∂volume, SlopeGrowth (law (r q)) (g q) B) :
    HasLocalExpMoment (slopeSize g) ∧ SlopeControl g (slopeSize g) := by
  have hm := upperSlope_measurable (g := g) hg
  have hv : ∀ᵐ q ∂volume, (∀ᵐ x ∂volume, upperSlope (g q) x ≠ ∞) ∧
      LpGrowth (torusVolume d) (fun x => |(upperSlope (g q) x).toReal|) (max 1 (1/c) * B) := by
    filter_upwards [hs] with q hq
    have hm' : Measurable (upperSlope (g q)) :=
      Measurable.of_uncurry_left (f := fun u => upperSlope (g u)) hm (x := q)
    exact hq.on_volume hm' (hp q) hc (hr q)
  constructor
  · apply HasLocalExpMoment.of_periodic_lpGrowth (f := slopeSize g) (B := max 1 (1/c) * B)
      (slopeSize_measurable hg) (slopeSize_periodic hp)
      (mul_nonneg (zero_le_one.trans (le_max_left 1 (1/c))) hB)
    exact hv.mono fun _ hx => hx.2
  exact slopeSize_control (g := g) hm hp hcont (hv.mono fun _ hx => hx.1)

end JabinWang.Inviscid
