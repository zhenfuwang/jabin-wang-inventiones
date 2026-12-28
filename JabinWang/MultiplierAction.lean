import JabinWang.AbsoluteMultiplier

/-!
# Integrating an unbounded multiplier against a weighted observation
-/

namespace JabinWang
open MeasureTheory Filter Set Real Finset
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {u k φ : Cell d → ℝ} {δ B C : ℝ}

namespace TorusMultiplier

variable (h : TorusMultiplier k)

/-- A fixed potential is used throughout the construction, including
the compactness step where the derivatives converge weakly in L¹. -/
noncomputable def field (h : TorusMultiplier k) : Fin d → Cell d → ℝ := h.potential.choose

theorem field_measurable (j : Fin d) : Measurable (h.field j) := h.potential.choose_spec.1 j

theorem field_periodic (j : Fin d) (a : Fin d → ℤ) :
    Function.Periodic (h.field j) (fun i => (a i : ℝ)) := h.potential.choose_spec.2.1 j a

theorem field_top (j : Fin d) : MemLp (h.field j) ∞ (torusVolume d) :=
  h.potential.choose_spec.2.2.1 j

theorem field_parts (φ : Cell d → ℝ) (hφ : PeriodicTest φ) :
    (∫ x, cellCenter k x * φ x ∂torusVolume d) =
      -(∑ j, ∫ x, h.field j x * cellPartial j φ x ∂torusVolume d) :=
  h.potential.choose_spec.2.2.2 φ hφ

theorem parts (φ : Cell d → ℝ) (hφ : PeriodicTest φ) :
    (∫ x, k x * φ x ∂torusVolume d) =
      (∫ x, k x ∂torusVolume d) * (∫ x, φ x ∂torusVolume d) -
        ∑ j, ∫ x, h.field j x * cellPartial j φ x ∂torusVolume d := by
  have he := h.field_parts φ hφ
  rw [integral_center_left h.integrable hφ,integral_center_right h.integrable hφ] at he
  linarith only [he]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
    {H : Fin d → Ω → ℝ}

theorem field_lift (hx : Measurable X)
    (ha : ∀ {P : Cell d → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ z ∂μ, P (X z))
    (j : Fin d) : MemLp (fun z => h.field j (X z)) ∞ μ := by
  refine memLp_top_of_bound ((h.field_measurable j).comp hx).aestronglyMeasurable
    (eLpNorm (h.field j) ∞ (torusVolume d)).toReal ?_
  exact ha (periodic_ae_bound (h.field_periodic j) (cell_linf_bound (h.field_top j)))

/-- Transfer the divergence representation to the original observation
space. Both b and its derivatives H may be signed. -/
theorem weighted (hm : Measurable k)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun j => (a j : ℝ))) (hx : Measurable X)
    (ha : ∀ {P : Cell d → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ z ∂μ, P (X z))
    (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ j ψ, PeriodicTest ψ →
      (∫ z, b z * cellPartial j ψ (X z) ∂μ) = -(∫ z, H j z * ψ (X z) ∂μ))
    (hi : Integrable (fun z => b z * k (X z)) μ) :
    (∫ z, b z * k (X z) ∂μ) =
      (∫ z, b z ∂μ) * (∫ x, k x ∂torusVolume d) -
        ∑ j, ∫ z, H j z * h.field j (X z) ∂μ := by
  obtain ⟨p,hp'⟩ := exists_torusWeight hx ha hb
  choose G hg using fun j => exists_torusWeight hx ha (hH j)
  have hgl (j) := periodic_locallyIntegrable (hg j).periodic (hg j).integrable
  have hd (j) := (hp'.partial (hg j) hx hb (hH j) (hw j)).weak_L1
    hp'.periodic hp'.integrable (hg j).periodic (hg j).integrable
  have hk : Integrable (cellCenter k) (torusVolume d) := h.integrable.sub (integrable_const _)
  have hc : Integrable (fun z => b z * cellCenter k (X z)) μ := by
    simp only [cellCenter,mul_sub]
    exact hi.sub (hb.mul_const _)
  obtain ⟨hj,he⟩ := hp'.eval (k := cellCenter k) (hm.sub measurable_const)
    (fun a x => by simp [cellCenter,hp a x]) hc
  have hr := torus_L1_parts hp'.periodic hp'.integrable hgl hd h.field_top hk h.field_parts hj
  rw [he] at hr
  simp only [cellCenter,mul_sub] at hr
  rw [integral_sub hi (hb.mul_const _),integral_mul_const] at hr
  rw [sub_eq_iff_eq_add'.mp hr, sub_eq_add_neg]
  rw [add_right_inj,neg_inj]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_comm (h.field j _)]
  exact ((hg j).eval (h.field_measurable j) (h.field_periodic j)
    ((hH j).mul_of_top_left (h.field_lift hx ha j))).2

end TorusMultiplier

end JabinWang
