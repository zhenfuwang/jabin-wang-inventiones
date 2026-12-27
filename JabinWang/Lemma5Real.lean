import JabinWang.MorreyCenteredWeak
import JabinWang.SobolevAction

/-!
# Lemma 5 on the torus for every real Sobolev exponent q > d

The continuous periodic representative is selected by a common sequence
of mollifiers. The centered maximal function of the q-th power of the
gradient is taken on the periodic Euclidean cover. The extended estimate
is valid at every pair of points. The finite estimate holds at almost
every first point, simultaneously for every second point.
-/

namespace JabinWang
open MeasureTheory Morrey
open scoped ENNReal

variable {d : ℕ} {q : ℝ} {f G : Cell d → ℝ} {g : Fin d → Cell d → ℝ}

noncomputable def lemma5Constant (d : ℕ) (q : ℝ) : ℝ := max 1 (morreyConstant d q)

theorem lemma5Constant_pos (d : ℕ) (q : ℝ) : 0 < lemma5Constant d q :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem Morrey.WeakFieldAt.extended (h : WeakFieldAt q f G)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ))) (x y : Cell d) :
    ENNReal.ofReal |representative f x - representative f y| ≤
      ENNReal.ofReal (lemma5Constant d q * ‖torusPoint (x-y)‖) * maxPower q G x ^ q⁻¹ := by
  have hC := lemma5Constant_pos d q
  by_cases he : ‖torusPoint (x-y)‖ = 0
  · obtain ⟨b,hb⟩ := torus_nearest x y
    have hh := dist_le_zero.mp (hb.trans_eq he)
    have hs := (congrArg (representative f) hh).trans (representative_periodic (hp b) y)
    simp [hs]
  by_cases ht : maxPower q G x = ∞
  · rw [ht, ENNReal.top_rpow_of_pos (inv_pos.mpr h.pos),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr
        (mul_pos hC (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)))).ne']
    exact le_top
  have hl := h.centered hp ht y
  have hle : morreyConstant d q ≤ lemma5Constant d q := le_max_right _ _
  refine (ENNReal.ofReal_le_ofReal (hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)))).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hC.le (norm_nonneg _)), ENNReal.toReal_rpow]
  exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le

noncomputable def Morrey.weakGradientSize (g : Fin d → Cell d → ℝ) (x : Cell d) :=
  ∑ j, |g j x|

theorem TorusW11.gradient_power_periodic (h : TorusW11 f g) (q : ℝ) (b : Fin d → ℤ) :
    Function.Periodic (fun x => |weakGradientSize g x| ^ q) (fun i => (b i : ℝ)) := by
  intro x
  simp only [weakGradientSize, fun j => h.periodic_grad j b x]

theorem TorusW11.field_at (h : TorusW11 f g) (hq : 1 ≤ q) (hd : (d : ℝ) < q)
    (hi : Integrable (fun x => |weakGradientSize g x| ^ q) (torusVolume d)) :
    WeakFieldAt q f (weakGradientSize g) := by
  have ht := h.gradient_power_periodic q
  refine ⟨hq,hd,h.locally_integrable,periodic_locallyIntegrable ht hi,fun j => ⟨g j,
    (h.weak j).weak_L1 h.periodic h.integrable (h.periodic_grad j) (h.integrable_grad j),
    h.local_grad j,ae_of_all _ fun x => ?_⟩⟩
  exact (Finset.single_le_sum (f := fun i => |g i x|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (le_abs_self _)

theorem lemma5 (h : TorusW11 f g) (hq : 1 ≤ q) (hd : (d : ℝ) < q)
    (hi : Integrable (fun x => |weakGradientSize g x| ^ q) (torusVolume d)) :
    Continuous (representative f) ∧ representative f =ᵐ[volume] f ∧
    (∀ b : Fin d → ℤ, Function.Periodic (representative f) (fun j => (b j : ℝ))) ∧
    (∀ x y, ENNReal.ofReal |representative f x - representative f y| ≤
      ENNReal.ofReal (lemma5Constant d q * ‖torusPoint (x-y)‖) *
        maxPower q (weakGradientSize g) x ^ q⁻¹) ∧
    (∀ᵐ x ∂torusVolume d, maxPower q (weakGradientSize g) x ≠ ∞ ∧
      ∀ y, |representative f x - representative f y| ≤ morreyConstant d q *
        ‖torusPoint (x-y)‖ * (maxPower q (weakGradientSize g) x).toReal ^ q⁻¹) := by
  have hv := h.field_at hq hd hi
  have ht := h.gradient_power_periodic q
  exact ⟨hv.continuous, hv.agree, fun b => representative_periodic (h.periodic b),
    hv.extended h.periodic, (centered_finite ht hi).mono fun _ hx =>
      ⟨hx, hv.centered h.periodic hx⟩⟩

theorem Morrey.gradient_power_integrable (hq : 0 < q)
    (hg : ∀ j, MemLp (g j) (ENNReal.ofReal q) (torusVolume d)) :
    Integrable (fun x => |weakGradientSize g x| ^ q) (torusVolume d) := by
  have hi : MemLp (weakGradientSize g) (ENNReal.ofReal q) (torusVolume d) :=
    memLp_finset_sum Finset.univ (f := fun j x => ‖g j x‖) (fun j _ => (hg j).norm)
  simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using
    hi.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top

/-- The estimate for a continuous version supplied by the caller. -/
theorem lemma5_of_memLp (hd : 0 < d) (hq : (d : ℝ) < q) (h : TorusW11 f g)
    (hf : Continuous f) (hg : ∀ j, MemLp (g j) (ENNReal.ofReal q) (torusVolume d)) :
    ∀ᵐ x ∂torusVolume d, maxPower q (weakGradientSize g) x ≠ ∞ ∧
      ∀ y, |f x - f y| ≤ morreyConstant d q *
        ‖torusPoint (x-y)‖ * (maxPower q (weakGradientSize g) x).toReal ^ q⁻¹ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hc,he,_,_,ha⟩ := lemma5 h (hd'.trans hq.le) hq
    (gradient_power_integrable (zero_lt_one.trans_le (hd'.trans hq.le)) hg)
  rwa [Measure.eq_of_ae_eq he hc hf] at ha

end JabinWang
