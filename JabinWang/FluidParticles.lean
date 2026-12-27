import JabinWang.FluidWeak
import JabinWang.SignedRate

/-!
# Mean-square convergence of particle vorticity for smooth solutions of (5)
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

variable {T : ℝ} {p : Scalar}

theorem signedTrace_eq {w : ℝ → Cell 2 → ℝ} (hT : 0 < T)
    (hf : Smooth f) (h : SignedTrace (Function.curry f) w 1 σ T)
    (ht : t ∈ Icc 0 T) : w t = Function.curry f t := by
  funext x
  have hc : ContinuousOn (fun s => w s x) (Icc 0 T) :=
    h.continuous.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs =>
      ⟨hs, trivial⟩
  have hd : Continuous (fun s => f (s,x)) := hf.1.continuous.comp
    (continuous_id.prodMk continuous_const)
  refine Measure.eqOn_Icc_of_ae_eq volume hT.ne ?_ hc hd.continuousOn ht
  filter_upwards [h.agree, ae_restrict_mem measurableSet_Icc] with s hs hst
  have hw : Continuous (w s) := h.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) fun _ => ⟨hst, trivial⟩
  exact congrFun (Measure.eq_of_ae_eq hs hw (hf.slice s).1.continuous) x

theorem Equation5.weak_vorticity (hu : SmoothVelocity u) (hp : Smooth p) (hT : 0 < T)
    (hm : ∀ t ∈ Icc 0 T, ∀ j, mean (u j) t = 0) (he : Equation5 u p σ T) :
    Equation4 1 (Function.curry (curl u)) σ T :=
  (weak_iff_classical hu.smooth_curl hT).mpr (he.to_vorticity hu hp hm)

/-- A positive diffusivity and a smooth solution of (5) suffice for
particle existence and the uniform vorticity error. The unit background
comes from normalizing a vorticity with vanishing total integral. -/
theorem Equation5.particles {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hu : SmoothVelocity u) (hp : Smooth p) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin 2) ℝ E)
    (hm : ∀ t ∈ Icc 0 T, ∀ j, mean (u j) t = 0) (he : Equation5 u p σ T) :
    ∃ (a C : ℝ) (ρ : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ),
      0 < a ∧ 0 ≤ C ∧
      ∀ N, 0 < N →
        (∃ w, FunctionEntropySolution (ρ N) w e 0 0 (biot (1 / a)) 0 σ T) ∧
        (ρ N 0 =ᵐ[Measure.pi fun _ => torusVolume 2]
          productDensity N (fun x => a * curl u (0,x) + 1)) ∧
        ∀ t ∈ Icc 0 T, ∀ ψ : Cell 2 → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
          vorticityMSE a 1 (ρ N t) (fun x => curl u (t,x)) ψ ≤ C / N := by
  let f := Function.curry (curl u)
  obtain ⟨a,b,v,ρ,ha,hw,h,hp'⟩ := corollary1_signed_vorticity hT hσ e
    (hu.smooth_curl.signed_data T) (he.weak_vorticity hu hp hT hm)
  have hzero : (∫ x, f 0 x ∂torusVolume 2) = 0 := hu.mean_curl 0
  have hb : b = 1 := by
    have hv : (∫ x, v 0 x ∂torusVolume 2) = 1 := (h.density 0 (left_mem_Icc.mpr hT.le)).2
    have hinit : v 0 =ᵐ[torusVolume 2] affine a b f 0 := ae_restrict_of_ae h.initial
    have hi : Integrable (f 0) (torusVolume 2) := (hu.smooth_curl.slice 0).integrable
    rw [integral_congr_ae hinit] at hv
    unfold affine at hv
    rw [integral_add (hi.const_mul a) (integrable_const b),
      integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul, hzero,
      mul_zero, zero_add] at hv
    exact hv
  subst b
  let K := functionKernel (biot (1 / a))
  let A := Real.exp (FirstOrder.quadraticGrowth K σ a
    (FirstOrder.size (affine a 1 f) T) * T) - 1
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (FirstOrder.quadraticGrowth_nonneg K hσ _ _) hT.le))
  have hl : 0 ≤ Real.log (Real.sqrt 2) :=
    Real.log_nonneg (Real.one_le_sqrt.mpr (by norm_num))
  refine ⟨a, 4 * (A + Real.log (Real.sqrt 2)) / a ^ 2, ρ, ha, by positivity, fun N hN =>
    ⟨(hp' N hN).1, ?_, ?_⟩⟩
  · obtain ⟨w,hw'⟩ := h.solution N hN
    exact hw'.initial_law
  intro s hs ψ hψ hbound
  have hr := (hp' N hN).2.2 s hs ψ hψ hbound
  rw [signedTrace_eq hT hu.smooth_curl hw hs] at hr
  rw [div_div, mul_comm (a ^ 2)]
  exact hr

end

end Fluid

end JabinWang
