import JabinWang.TorusRegularity
import JabinWang.PeriodicParts

/-!
# Affine transformations preserve the second-order Sobolev hypotheses
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {p : ℝ≥0∞} {M : ℝ} {f g : Cell d → ℝ} {j : Fin d}

theorem CellLpAt.scale (hf : CellLpAt f p M) (a b : ℝ) :
    CellLpAt (fun x => a * f x) p (|a| * M + |b|) := by
  refine ⟨measurable_const.mul hf.measurable, fun n x => by simp only [hf.periodic n x],
    hf.mem.const_mul a, ?_⟩
  change (eLpNorm (a • f) p (torusVolume d)).toReal ≤ _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hf.bound (abs_nonneg a)).trans
    (le_add_of_nonneg_right (abs_nonneg b))

theorem CellLpAt.affine (hf : CellLpAt f p M) (hp : 1 ≤ p) (a b : ℝ) :
    CellLpAt (fun x => a * f x + b) p (|a| * M + |b|) := by
  have hm : MemLp (a • f) p (torusVolume d) := hf.mem.const_mul a
  have hc : MemLp (fun _ => b) p (torusVolume d) := memLp_const _
  refine ⟨(measurable_const.mul hf.measurable).add measurable_const,
    fun n x => by simp only [hf.periodic n x], hm.add hc, ?_⟩
  have he := eLpNorm_add_le hm.aestronglyMeasurable hc.aestronglyMeasurable hp
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hm.eLpNorm_ne_top, hc.eLpNorm_ne_top⟩) he).trans ?_
  rw [ENNReal.toReal_add hm.eLpNorm_ne_top hc.eLpNorm_ne_top, eLpNorm_const_smul,
    eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (NeZero.ne _), measure_univ,
    ENNReal.one_rpow, mul_one, ENNReal.toReal_mul, toReal_enorm, toReal_enorm,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left hf.bound (abs_nonneg a)) le_rfl

theorem TorusPartial.scale (h : TorusPartial f g j) (a : ℝ) :
    TorusPartial (fun x => a * f x) (fun x => a * g x) j := by
  intro ψ hψ
  simp only [mul_assoc, integral_const_mul, h ψ hψ, mul_neg]

theorem TorusPartial.affine (h : TorusPartial f g j) (hi : Integrable f (torusVolume d))
    (a b : ℝ) : TorusPartial (fun x => a * f x + b) (fun x => a * g x) j := by
  intro ψ hψ
  have hd := hψ.partial j
  simp only [add_mul, mul_assoc]
  rw [integral_add ((hd.integrable_mul_right hi).const_mul a) (hd.integrable.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul, hψ.integral_partial, h ψ hψ]
  ring

theorem TorusSobolevAt.affine (h : TorusSobolevAt f p M) (hp : 1 ≤ p) (a b : ℝ) :
    TorusSobolevAt (fun x => a * f x + b) p (|a| * M + |b|) := by
  obtain ⟨hf, G, H, hg, hh⟩ := h
  exact ⟨hf.affine hp a b, fun i x => a * G i x, fun k x => a * H k x,
    fun i => ⟨(hg i).1.scale a b, (hg i).2.affine (hf.mem.integrable hp) a b⟩,
    fun k => ⟨(hh k).1.scale a b, (hh k).2.scale a⟩⟩

theorem TorusSobolev.affine (h : TorusSobolev f M) (a b : ℝ) :
    TorusSobolev (fun x => a * f x + b) (|a| * M + |b|) := by
  have cast {g : Cell d → ℝ} {B : ℝ} :
      CellLp g B ↔ CellLpAt g ((d + 1 : ℕ) : ℝ≥0∞) B :=
    ⟨fun h => ⟨h.measurable, h.periodic, h.mem, h.bound⟩,
      fun h => ⟨h.measurable, h.periodic, h.mem, h.bound⟩⟩
  simp only [TorusSobolev, cast] at h ⊢
  exact TorusSobolevAt.affine h (by simp) a b

end JabinWang
