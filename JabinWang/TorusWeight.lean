import JabinWang.WeightedImage
import JabinWang.DivergenceSize
import JabinWang.TorusSobolev

/-!
# A weighted image on the torus

Wrap a displacement into the half-open cell and extend the resulting
density periodically. Absolute continuity of the displacement law
suffices for signed integrable weights. A relative-coordinate identity
then becomes an ordinary distributional derivative on the torus.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → Cell d} {b H : Ω → ℝ} {p g k : Cell d → ℝ}

/-- Reduction modulo the integer lattice in each coordinate. -/
noncomputable def fracCell (x : Cell d) : Cell d := fun i => Int.fract (x i)

theorem measurable_fracCell : Measurable (fracCell (d := d)) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i).fract

theorem fracCell_periodic (a : Fin d → ℤ) : Function.Periodic fracCell (fun j => (a j : ℝ)) :=
  fun x => funext fun i => Int.fract_add_intCast (x i) (a i)

theorem fracCell_ae : ∀ᵐ x ∂torusVolume d, fracCell x = x := by
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
    with x hx
  exact funext fun j => Int.fract_eq_self.mpr (hx j trivial)

theorem periodic_fracCell (hk : ∀ a : Fin d → ℤ, Function.Periodic k (fun j => (a j : ℝ)))
    (x : Cell d) : k (fracCell x) = k x := by
  have he : fracCell x + (fun j => (⌊x j⌋ : ℝ)) = x := by
    ext j
    simp only [fracCell, Pi.add_apply, Int.fract, sub_add_cancel]
  exact (hk (fun j => ⌊x j⌋) (fracCell x)).symm.trans (congrArg k he)

theorem fracCell_ac (hx : Measurable X)
    (ha : ∀ {P : Cell d → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ z ∂μ, P (X z)) :
    μ.map (fracCell ∘ X) ≪ torusVolume d := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hz => ?_
  let f := fun x => S.indicator (fun _ => (1 : ℝ)) (fracCell x)
  have hp (a : Fin d → ℤ) : Function.Periodic f (fun j => (a j : ℝ)) :=
    fun x => congrArg (S.indicator (fun _ => (1 : ℝ))) (fracCell_periodic a x)
  have h0 : ∀ᵐ x ∂torusVolume d, f x = 0 := by
    have hn : ∀ᵐ x ∂torusVolume d, x ∉ S := by simpa [ae_iff] using hz
    filter_upwards [fracCell_ae, hn] with x he hn
    simp [f, he, hn]
  have hv := ha (periodic_ae_of_cell (p := fun v => v = 0) hp h0)
  have hn : ∀ᵐ z ∂μ, fracCell (X z) ∉ S := by
    filter_upwards [hv] with z h
    intro hz'
    simp [f, hz'] at h
  rw [Measure.map_apply (measurable_fracCell.comp hx) hS]
  simpa only [ae_iff, not_not, preimage, Function.comp_apply] using hn

/-- A periodic representative of a weighted image under a position map. -/
structure TorusWeight (μ : Measure Ω) (X : Ω → Cell d) (b : Ω → ℝ) (p : Cell d → ℝ) : Prop
    extends WeightedImage μ (fracCell ∘ X) b (torusVolume d) p where
  periodic : ∀ a : Fin d → ℤ, Function.Periodic p (fun j => (a j : ℝ))

theorem exists_torusWeight (hx : Measurable X)
    (ha : ∀ {P : Cell d → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ z ∂μ, P (X z))
    (hb : Integrable b μ) : ∃ p, TorusWeight μ X b p := by
  obtain ⟨q, hq⟩ := exists_weightedImage (measurable_fracCell.comp hx) (fracCell_ac hx ha) hb
  have he : q =ᵐ[torusVolume d] q ∘ fracCell := fracCell_ae.mono fun x h => congrArg q h.symm
  refine ⟨q ∘ fracCell, ⟨hq.measurable.comp measurable_fracCell, hq.integrable.congr he, ?_⟩,
    fun a x => congrArg q (fracCell_periodic a x)⟩
  intro g hm hi
  obtain ⟨hu, hv⟩ := hq.pair hm hi
  exact ⟨hu.congr (he.mul (ae_eq_refl g)), (integral_congr_ae (he.symm.mul (ae_eq_refl g))).trans hv⟩

theorem TorusWeight.eval (h : TorusWeight μ X b p)
    (hm : Measurable k) (hk : ∀ a : Fin d → ℤ, Function.Periodic k (fun j => (a j : ℝ)))
    (hi : Integrable (fun z => b z * k (X z)) μ) :
    Integrable (fun y => p y * k y) (torusVolume d) ∧
      (∫ y, p y * k y ∂torusVolume d) = ∫ z, b z * k (X z) ∂μ := by
  have he : (fun z => b z * k ((fracCell ∘ X) z)) = fun z => b z * k (X z) :=
    funext fun _ => congrArg (_ * ·) (periodic_fracCell hk _)
  simpa only [he] using h.pair hm (he.symm ▸ hi)

theorem TorusWeight.test (h : TorusWeight μ X b p) (hx : Measurable X)
    (hb : Integrable b μ) (hk : PeriodicTest k) :
    (∫ y, p y * k y ∂torusVolume d) = ∫ z, b z * k (X z) ∂μ := by
  refine (h.eval hk.1.continuous.measurable hk.2 ?_).2
  obtain ⟨C, hC⟩ := hk.bounded
  exact hb.mul_of_top_left (memLp_top_of_bound
    (hk.1.continuous.measurable.comp hx).aestronglyMeasurable C (ae_of_all _ fun _ => hC _))

theorem TorusWeight.partial (h : TorusWeight μ X b p) (hg : TorusWeight μ X H g)
    (hx : Measurable X) (hb : Integrable b μ) (hH : Integrable H μ) {j : Fin d}
    (hd : ∀ ψ, PeriodicTest ψ →
      (∫ z, b z * cellPartial j ψ (X z) ∂μ) = -(∫ z, H z * ψ (X z) ∂μ)) :
    TorusPartial p g j := by
  intro ψ hψ
  rw [h.test hx hb (hψ.partial j), hg.test hx hH hψ, hd ψ hψ, neg_neg]

end JabinWang
