import JabinWang.SmoothMagnitude
import JabinWang.Proposition2

/-!
# An L¹ multiplier bound on periodic Sobolev tests
-/

namespace JabinWang
open MeasureTheory Filter Set Real Finset
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {u k φ : Cell d → ℝ} {δ B C : ℝ}

/-- Multiplication by `k` is bounded from smooth tests with their
W¹,¹ norm into L¹. The integrability field ensures that all test
integrals are genuine Lebesgue integrals. -/
structure TorusMultiplier (k : Cell d → ℝ) : Prop where
  integrable : Integrable k (torusVolume d)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, PeriodicTest φ →
    (∫ x, |k x * φ x| ∂torusVolume d) ≤
      C * ((∫ x, |φ x| ∂torusVolume d) + testVariation φ)

namespace TorusMultiplier

theorem of_bound (hm : AEStronglyMeasurable k (torusVolume d)) (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂torusVolume d, |k x| ≤ B) : TorusMultiplier k := by
  have hi : Integrable k (torusVolume d) := Integrable.of_bound hm B hb
  refine ⟨hi,B,hB,fun φ hφ => ?_⟩
  rw [mul_add]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hB (testVariation_nonneg _))
  rw [← integral_const_mul]
  refine integral_mono_ae (hφ.integrable_mul_right hi).abs (hφ.integrable.abs.const_mul _) ?_
  filter_upwards [hb] with x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem of_top (h : MemLp k ∞ (torusVolume d)) : TorusMultiplier k :=
  of_bound h.1 ENNReal.toReal_nonneg (cell_linf_bound h)

theorem mono (h : TorusMultiplier k) (hm : AEStronglyMeasurable u (torusVolume d))
    (hle : ∀ᵐ x ∂torusVolume d, |u x| ≤ |k x|) : TorusMultiplier u := by
  have hi := h.integrable.mono hm hle
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨hi,C,hC,fun φ hφ => le_trans ?_ (hb φ hφ)⟩
  refine integral_mono_ae (hφ.integrable_mul_right hi).abs
    (hφ.integrable_mul_right h.integrable).abs ?_
  filter_upwards [hle] with x hx
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem absolute (h : TorusMultiplier k) : TorusMultiplier (fun x => |k x|) :=
  h.mono h.integrable.abs.aestronglyMeasurable (ae_of_all _ fun _ => (abs_abs _).le)

theorem add (h : TorusMultiplier k) (h' : TorusMultiplier u) :
    TorusMultiplier (fun x => k x + u x) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨D,hD,ha⟩ := h'.bound
  refine ⟨h.integrable.add h'.integrable, C+D, add_nonneg hC hD, fun φ hφ => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hb φ hφ) (ha φ hφ))
  have hi := hφ.integrable_mul_right h.integrable
  have hj := hφ.integrable_mul_right h'.integrable
  rw [← integral_add hi.abs hj.abs]
  simp only [add_mul]
  exact integral_mono (hi.add hj).abs (hi.abs.add hj.abs) fun x => abs_add_le _ _

/-- Centering a multiplier yields a bounded divergence potential. -/
theorem centered (h : TorusMultiplier k) :
    NegSobolev (d := d) (fun (_ : Unit) φ => ∫ x, cellCenter k x * φ x ∂torusVolume d) := by
  have hi (_ : Unit) : Integrable (cellCenter k) (torusVolume d) :=
    h.integrable.sub (integrable_const _)
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨3*C, (testLinear_of_integrable (k := fun _ => cellCenter k) hi).potentialSize
    (by positivity) ?_⟩
  intro i φ hφ
  rw [integral_center_left h.integrable hφ]
  refine abs_integral_le_integral_abs.trans ((hb _ hφ.center).trans ?_)
  rw [hφ.center_variation]
  refine (mul_le_mul_of_nonneg_left (add_le_add hφ.poincare le_rfl) hC).trans_eq ?_
  ring

theorem potential (h : TorusMultiplier k) :
    ∃ (V : Fin d → Cell d → ℝ), (∀ j, Measurable (V j)) ∧
      (∀ j, ∀ b : Fin d → ℤ, Function.Periodic (V j) (fun i => (b i : ℝ))) ∧
      (∀ j, MemLp (V j) ∞ (torusVolume d)) ∧
      ∀ φ, PeriodicTest φ → (∫ x, cellCenter k x * φ x ∂torusVolume d) =
        -(∑ j, ∫ x, V j x * cellPartial j φ x ∂torusVolume d) := by
  obtain ⟨B,_,V,he,hb⟩ := h.centered
  exact ⟨V (), fun j => (hb () j).1, fun j => (hb () j).2.1, fun j =>
    MemLp.of_bound (hb () j).1.aestronglyMeasurable B (hb () j).2.2,he ()⟩

theorem absolutePotential (h : TorusMultiplier k) : AbsolutePotential k := by
  obtain ⟨V,_,_,hb,he⟩ := h.absolute.potential
  refine ⟨∫ x, |k x| ∂torusVolume d,V,hb,fun φ hφ => ?_⟩
  have hx := he φ hφ
  rw [integral_center_left h.integrable.abs hφ,integral_center_right h.integrable.abs hφ] at hx
  exact (sub_eq_iff_eq_add'.mp hx).trans (sub_eq_add_neg _ _).symm

end TorusMultiplier

end JabinWang
