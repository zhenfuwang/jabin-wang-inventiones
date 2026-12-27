import JabinWang.PairTestSpace
import Mathlib.Analysis.Seminorm

/-!
# The L² time seminorm on pair tests

Take the infimum of the L² norms over all admissible envelopes and
weak derivatives. This avoids choosing a pointwise essential supremum
as a measurable function of time. An optimal envelope is unnecessary.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {d : ℕ} {t : ℝ} {φ ψ : ℝ → (Fin 2 → Cell d) → ℝ}
  {D H : Fin d → ℝ → (Fin 2 → Cell d) → ℝ} {M P : ℝ → ℝ}

noncomputable def pairEnvelopeNorm (M : ℝ → ℝ) (t : ℝ) :=
  (eLpNorm M 2 (volume.restrict (Ioc 0 t))).toReal

theorem PairRegular.norm_sq (h : PairRegular φ D M t) :
    pairEnvelopeNorm M t ^ 2 = ∫ u in Ioc 0 t, M u ^ 2 := by
  rw [pairEnvelopeNorm, ← Lp.norm_toLp M h.memLp, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.memLp.coeFn_toLp] with x hx
  simp only [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs, sq_abs]

theorem PairRegular.norm_add_le (h : PairRegular φ D M t) (k : PairRegular ψ H P t) :
    pairEnvelopeNorm (M + P) t ≤ pairEnvelopeNorm M t + pairEnvelopeNorm P t := by
  have hf := h.memLp.2.ne
  have hg := k.memLp.2.ne
  rw [pairEnvelopeNorm, pairEnvelopeNorm, pairEnvelopeNorm, ← ENNReal.toReal_add hf hg]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
    (eLpNorm_add_le h.memLp.1 k.memLp.1 (by norm_num))

theorem pairEnvelopeNorm_smul (M : ℝ → ℝ) (r t : ℝ) :
    pairEnvelopeNorm (|r| • M) t = ‖r‖ * pairEnvelopeNorm M t := by
  simp only [pairEnvelopeNorm, eLpNorm_const_smul, ENNReal.toReal_mul,
    toReal_enorm, Real.norm_eq_abs, abs_abs]

namespace PairSize

def sizes (g : pairTestSpace d t) : Set ℝ :=
  {B | ∃ D M, PairRegular g.val D M t ∧ B = pairEnvelopeNorm M t}

theorem nonempty (g : pairTestSpace d t) : (sizes g).Nonempty := by
  obtain ⟨D, M, h⟩ := mem_pairTestSpace.mp g.property
  exact ⟨_, D, M, h, rfl⟩

theorem bounded (g : pairTestSpace d t) : BddBelow (sizes g) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact ENNReal.toReal_nonneg

noncomputable def value (g : pairTestSpace d t) := sInf (sizes g)

theorem le {g : pairTestSpace d t} (h : PairRegular g.val D M t) :
    value g ≤ pairEnvelopeNorm M t :=
  csInf_le (bounded g) ⟨_, _, h, rfl⟩

theorem closed (g : pairTestSpace d t) {S : Set ℝ} (hs : IsClosed S)
    (h : ∀ D M, PairRegular g.val D M t → pairEnvelopeNorm M t ∈ S) :
    value g ∈ S := by
  refine closure_minimal (s := sizes g) ?_ hs (csInf_mem_closure (nonempty g) (bounded g))
  rintro _ ⟨D, M, hM, rfl⟩
  exact h D M hM

theorem nonneg (g : pairTestSpace d t) : 0 ≤ value g :=
  closed g isClosed_Ici fun _ _ _ => ENNReal.toReal_nonneg

theorem add_le (g k : pairTestSpace d t) : value (g + k) ≤ value g + value k := by
  refine closed g (S := {u | value (g + k) ≤ u + value k})
    (isClosed_le continuous_const (continuous_id.add continuous_const)) fun D M hM => ?_
  refine closed k (S := {v | value (g + k) ≤ pairEnvelopeNorm M t + v})
    (isClosed_le continuous_const (continuous_const.add continuous_id)) fun H P hP => ?_
  exact (le (g := g + k) (hM.add hP)).trans (hM.norm_add_le hP)

theorem smul_le (r : ℝ) (g : pairTestSpace d t) : value (r • g) ≤ ‖r‖ * value g := by
  refine closed g (S := {u | value (r • g) ≤ ‖r‖ * u})
    (isClosed_le continuous_const (continuous_const.mul continuous_id)) fun D M hM => ?_
  exact (le (g := r • g) (hM.smul r)).trans_eq (pairEnvelopeNorm_smul _ _ _)

theorem zero : value (0 : pairTestSpace d t) = 0 := by
  refine le_antisymm ?_ (nonneg _)
  simpa using smul_le (0 : ℝ) (0 : pairTestSpace d t)

end PairSize

noncomputable def pairTestSeminorm (d : ℕ) (t : ℝ) : Seminorm ℝ (pairTestSpace d t) :=
  Seminorm.ofSMulLE PairSize.value PairSize.zero PairSize.add_le PairSize.smul_le

theorem PairRegular.seminorm_le {g : pairTestSpace d t} (h : PairRegular g.val D M t) :
    pairTestSeminorm d t g ≤ pairEnvelopeNorm M t :=
  PairSize.le h

end JabinWang
