import JabinWang.JFA.MomentPower
import JabinWang.JFA.PairedTesting

/-!
# A discounted phase moment test

The negative velocity gradient is the vector part of the paired test.
This sign cancels the score of the weak solution. The Laplacian below
is computed in an arbitrary orthonormal basis.
-/

namespace JabinWang.JFA
open MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} (n : ℕ) (k C : ℝ)

def radTime (u : Point V) := phaseRadius u.2

def momentTest (n : ℕ) (k C : ℝ) (u : Point V) :=
  Real.exp (-C * u.1) * capPower n k (radTime u)

def momentVector (n : ℕ) (k C : ℝ) (u : Point V) :=
  (-2 * Real.exp (-C * u.1) * capFirst n k (radTime u)) • u.2.2

theorem radTime_smooth : ContDiff ℝ ∞ (radTime (V := V)) := phaseRadius_smooth.comp contDiff_snd

omit [InnerProductSpace ℝ V] in
theorem radTime_pos (u : Point V) : 0 < radTime u := phaseRadius_pos _

theorem momentTest_smooth : ContDiff ℝ ∞ (momentTest (V := V) n k C) :=
  (contDiff_const.mul contDiff_fst).exp.mul (capPower_smooth n k radTime_smooth radTime_pos)

theorem momentVector_smooth : ContDiff ℝ ∞ (momentVector (V := V) n k C) :=
  ((contDiff_const.mul (contDiff_const.mul contDiff_fst).exp).mul
    (capFirst_smooth n k radTime_smooth radTime_pos)).smul contDiff_snd.snd

theorem radTime_derivative (u v : Point V) :
    fderiv ℝ radTime u v = 2 * (⟪u.2.1,v.2.1⟫ + ⟪u.2.2,v.2.2⟫) := by
  let P : Point V →L[ℝ] V := (fst ℝ V V).comp (snd ℝ ℝ (Phase V))
  let Q : Point V →L[ℝ] V := (snd ℝ V V).comp (snd ℝ ℝ (Phase V))
  have hp := P.hasFDerivAt (x := u)
  have hq := Q.hasFDerivAt (x := u)
  have h := ((hp.norm_sq.const_add 1).add hq.norm_sq).fderiv
  change fderiv ℝ ((fun x => 1 + ‖P x‖^2) + (fun x => ‖Q x‖^2)) u v = _
  rw [h]
  simp [P,Q,two_mul]
  ring

theorem momentTest_derivative (u v : Point V) :
    fderiv ℝ (momentTest n k C) u v =
      Real.exp (-C*u.1) * (-C * v.1 * capPower n k (radTime u) +
        2 * capFirst n k (radTime u) * (⟪u.2.1,v.2.1⟫ + ⟪u.2.2,v.2.2⟫)) := by
  have hp := ((hasFDerivAt_fst (𝕜 := ℝ) (p := u)).const_mul (-C)).exp
  have hr := (capPower_derivative n k (radTime_pos u)).comp_hasFDerivAt u
    (radTime_smooth.differentiable (by simp) u).hasFDerivAt
  change fderiv ℝ ((fun x : Point V => Real.exp (-C*x.1)) * (capPower n k ∘ radTime)) u v = _
  rw [(hp.mul hr).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply,radTime_derivative,
    show (fst ℝ ℝ (Phase V)) v = v.1 from rfl]
  ring

theorem momentVector_derivative (u : Point V) (a : V) (ha : ‖a‖ = 1) :
    fderiv ℝ (fun z => ⟪a,momentVector n k C z⟫) u (0,0,a) =
      -Real.exp (-C*u.1) * (2 * capFirst n k (radTime u) +
        4 * capSecond n k (radTime u) * (⟪u.2.2,a⟫ * ⟪a,u.2.2⟫)) := by
  let Q : Point V →L[ℝ] V := (snd ℝ V V).comp (snd ℝ ℝ (Phase V))
  have hp := (((hasFDerivAt_fst (𝕜 := ℝ) (p := u)).const_mul (-C)).exp).const_mul (-2)
  have hr := (capFirst_derivative n k (radTime_pos u)).comp_hasFDerivAt u
    (radTime_smooth.differentiable (by simp) u).hasFDerivAt
  have hq := (hasFDerivAt_const a u (𝕜 := ℝ)).inner ℝ Q.hasFDerivAt
  have he : (fun z => ⟪a,momentVector n k C z⟫) =
      ((fun x : Point V => -2 * Real.exp (-C*x.1)) * (capFirst n k ∘ radTime)) *
        (fun x => ⟪a,Q x⟫) := by
    funext x
    simp [Q,momentVector,real_inner_smul_right]
  rw [he,((hp.mul hr).mul hq).fderiv]
  simp [add_apply,radTime_derivative,Q,fderivInnerCLM_apply,real_inner_self_eq_norm_sq,ha]
  ring

theorem divV_momentVector (e : OrthonormalBasis (Fin d) ℝ V) (u : Point V) :
    divV e (momentVector n k C) u =
      -Real.exp (-C*u.1) * (2 * capFirst n k (radTime u) * d +
        4 * capSecond n k (radTime u) * ‖u.2.2‖ ^ 2) := by
  unfold divV
  simp_rw [momentVector_derivative n k C u _ (e.norm_eq_one _)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,e.sum_inner_mul_inner,
    real_inner_self_eq_norm_sq,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end JabinWang.JFA
