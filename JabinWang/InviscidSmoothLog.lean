import JabinWang.InviscidRate
import JabinWang.SmoothScore
import JabinWang.SmoothReference
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A global smooth logarithmic test

The reference has a positive lower bound only on the closed interval.
A smooth scalar cutoff makes the logarithm safe everywhere and leaves
the entire spatial jet and the time derivative on the interval unchanged.
-/

namespace JabinWang.Inviscid
open Real Set Filter Finset
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {r : ℝ → Cell d → ℝ} {c t q : ℝ} {φ : ℝ × Cell d → ℝ}

theorem Test.partial (h : Test φ) (q : ℝ) (j : Fin d) :
    (fun x => spacePartial j φ (q, x)) = cellPartial j (fun x => φ (q, x)) := by
  funext x
  have hd := (h.smooth.differentiable (by simp) (q, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) q x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  unfold cellPartial spacePartial
  rw [show fderiv ℝ (fun y => φ (q, y)) x = _ from hd.fderiv]
  simp [spaceAxis]

theorem Test.time (h : Test φ) (q : ℝ) (x : Cell d) :
    timeDerivative φ (q, x) = deriv (fun s => φ (s, x)) q := by
  have hl : HasDerivAt (fun s => (s, x)) ((1, 0) : ℝ × Cell d) q :=
    (hasDerivAt_id' q).prodMk (hasDerivAt_const _ _)
  exact ((h.smooth.differentiable (by simp) (q, x)).hasFDerivAt.comp_hasDerivAt q hl).deriv.symm

private noncomputable def positivePart (c u : ℝ) : ℝ :=
  let a := smoothTransition (4 * u / c - 1)
  a * u + (1 - a) * c

private theorem positivePart_pos (hc : 0 < c) (u : ℝ) : 0 < positivePart c u := by
  unfold positivePart
  dsimp only
  by_cases h : u ≤ 0
  · rw [smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le).trans zero_le_one))]
    simpa using hc
  have hu := lt_of_not_ge h
  have ha := smoothTransition.nonneg (4 * u / c - 1)
  rcases (smoothTransition.le_one (4 * u / c - 1)).eq_or_lt with he|hl
  · simpa [he] using hu
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha hu.le) (mul_pos (sub_pos.mpr hl) hc)

private theorem positivePart_eq (hc : 0 < c) {u : ℝ} (hu : c / 2 < u) :
    positivePart c u = u := by
  have hh : 1 ≤ 4 * u / c - 1 := le_sub_iff_add_le.mpr ((le_div_iff₀ hc).mpr (by linarith))
  simp [positivePart, smoothTransition.one_of_one_le hh]

noncomputable def safeLog (c : ℝ) (r : ℝ → Cell d → ℝ) (z : ℝ × Cell d) :=
  log (positivePart c (r z.1 z.2))

theorem safeLog_test (hr : SmoothReference r t c) (hc : 0 < c) :
    Test (safeLog c r) := by
  have ha : ContDiff ℝ ∞ (fun u => smoothTransition (4 * u / c - 1)) :=
    smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const c).sub
      contDiff_const)
  have hb : ContDiff ℝ ∞ (positivePart c) :=
    (ha.mul contDiff_id).add ((contDiff_const.sub ha).mul contDiff_const)
  refine ⟨(hb.comp hr.smooth).log fun z => (positivePart_pos hc _).ne', ?_⟩
  intro b z
  simp [safeLog, hr.periodic z.1 b z.2]

theorem safeLog_eq (hr : SmoothReference r t c) (hc : 0 < c) (hq : q ∈ Icc 0 t) :
    (fun x => safeLog c r (q, x)) = fun x => log (r q x) := by
  funext x
  exact congrArg log (positivePart_eq hc ((half_lt_self hc).trans_le (hr.lower q hq x)))

theorem safeLog_time (hr : SmoothReference r t c) (hc : 0 < c) (hq : q ∈ Icc 0 t)
    (x : Cell d) :
    timeDerivative (safeLog c r) (q, x) = deriv (fun u => r u x) q / r q x := by
  have hd : ContDiff ℝ ∞ (fun u => r u x) := hr.smooth.comp (contDiff_id.prodMk contDiff_const)
  have he : (fun u => safeLog c r (u, x)) =ᶠ[𝓝 q] fun u => log (r u x) := by
    filter_upwards [hd.continuous.continuousAt.eventually
      (lt_mem_nhds ((half_lt_self hc).trans_le (hr.lower q hq x)))] with u hu
    exact congrArg log (positivePart_eq hc hu)
  rw [(safeLog_test hr hc).time, he.deriv_eq,
    deriv.log (hd.differentiable (by simp) q) (hc.trans_le (hr.lower q hq x)).ne']

theorem safeLog_grad (hr : SmoothReference r t c) (hc : 0 < c) (hq : q ∈ Icc 0 t) :
    testGradient (safeLog c r) q = logScore (r q) := by
  funext j
  exact ((safeLog_test hr hc).partial q j).trans (congrArg (cellPartial j) (safeLog_eq hr hc hq))

theorem logScore_partial {p : Cell d → ℝ} (hr : PeriodicTest p) (hp : ∀ x, 0 < p x)
    (j : Fin d) (x : Cell d) :
    cellPartial j (logScore p j) x =
      cellPartial j (cellPartial j p) x / p x - (logScore p j x) ^ 2 := by
  have hg : PeriodicTest (logScore p j) := (log_test hr hp).partial j
  have hid : (fun y => p y * logScore p j y) = cellPartial j p := by
    funext y
    rw [logScore_eq hr hp, mul_div_cancel₀ _ (hp y).ne']
  have he : cellPartial j (cellPartial j p) x =
      cellPartial j p x * logScore p j x + p x * cellPartial j (logScore p j) x := by
    calc
      _ = cellPartial j (fun y => p y * logScore p j y) x := by rw [hid]
      _ = _ := by
        simp only [cellPartial, fderiv_fun_mul (hr.1.differentiable (by simp) x)
          (hg.1.differentiable (by simp) x), ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
  rw [he, ← show p x * logScore p j x = cellPartial j p x from congrFun hid x]
  field_simp [(hp x).ne']
  ring

theorem power_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : Fin d → E}
    (he : Orthonormal ℝ e) (g : ℝ → Fin d → Cell d → ℝ) (z : ℝ × Cell d) :
    testPower e g z = ∑ j, (g z.1 j z.2) ^ 2 := by
  unfold testPower
  rw [← real_inner_self_eq_norm_sq]
  simp [gradientVector, sum_inner, inner_sum, real_inner_smul_right, real_inner_smul_left,
    orthonormal_iff_ite.mp he, sq]

theorem safeLog_lap (hr : SmoothReference r t c) (hc : 0 < c) (hq : q ∈ Icc 0 t)
    (x : Cell d) :
    testLap (safeLog c r) (q, x) =
      (∑ j, cellPartial j (cellPartial j (r q)) x) / r q x -
        ∑ j, (logScore (r q) j x) ^ 2 := by
  rw [sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have h := safeLog_test hr hc
  have hij : (fun x => spacePartial j (safeLog c r) (q, x)) = logScore (r q) j :=
    congrFun (safeLog_grad hr hc hq) j
  refine (congrFun ((h.derivative j).partial q j) x).trans ?_
  rw [hij]
  exact logScore_partial (hr.slice q) (fun y => hc.trans_le (hr.lower q hq y)) j x

end JabinWang.Inviscid
