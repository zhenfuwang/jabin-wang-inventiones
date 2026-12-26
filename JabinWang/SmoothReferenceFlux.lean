import JabinWang.SmoothReferenceTime
import JabinWang.Theorem1Closed

/-!
# Theorem 1 with a pointwise reference equation

Test the two distributions directly on the reflected smooth density.
Only the divergence of the external field needs a weak interpretation.
The expanded equation may hold almost everywhere in space and time.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The expanded form of (2). No regularization or choice of potentials
is used in this expression. -/
def PointwiseReferenceEquation (κ : KernelDistribution d) (F : Cell d → E) (f : Cell d → ℝ)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ t : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d,
    deriv (fun u => r u x) s =
      σ * (∑ j, cellPartial j (cellPartial j (r s)) x) -
        ((∑ j, (⟪F x, e j⟫ + κ j (fun y => r s (x - y))) * cellPartial j (r s) x) +
          r s x * (f x + kernelDiv κ () (fun y => r s (x - y))))

theorem NegSobolev.convolution_test {ι : Type*} {A : CellAction d ι}
    (h : NegSobolev A) {p : Cell d → ℝ} (hp : PeriodicTest p) (a : ι) (x : Cell d) :
    kernelConvolution A a p x = A a (fun y => p (x - y)) := by
  rw [hp.w11.convolution_eq, sobolevAction, (h.smooth_tendsto a (hp.reflect x)).limUnder_eq]

variable {κ : KernelDistribution d} {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}
  {r : ℝ → Cell d → ℝ} {t c σ σN : ℝ} {ρ : ℝ → (Fin N → Cell d) → ℝ}

theorem SmoothReference.torusFlux (h : SmoothReference r t c) (ht : 0 ≤ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (heq : PointwiseReferenceEquation κ F f r e σ t) :
    TorusFluxEquation κ F r e σ t := by
  obtain ⟨_, hs⟩ := h.slab
  apply (torusFlux_iff_time ht (kernelSplit_chosen hk hd) hs he hF).mpr
  apply h.time_equation ht
  filter_upwards [heq] with s heq'
  filter_upwards [heq'] with x hx
  rw [hx]
  simp only [referenceSource, classicalFields, Equiv.symm_apply_apply]
  simp [inner_add_left, sum_inner, real_inner_smul_left,
    orthonormal_iff_ite.mp he, hk.convolution_test (h.slice s), hd.convolution_test (h.slice s)]

theorem SmoothReference.compactFlux (h : SmoothReference r t c) (ht : 0 < t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (heq : PointwiseReferenceEquation κ F f r e σ t) :
    CompactFluxEquation κ F r e σ t :=
  ((torusFlux_iff_spaceTime ht ((h.regularity ht.le).data (referenceExponent_mem d)).1 hk hd
    he hF).mp (h.torusFlux ht.le hk hd he hF heq)).compact

/-- The supplied reference works at every time. Only the particle
density needs a choice of representative. -/
theorem theorem1_smooth_reference (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ)
    (hσN : σ ≤ σN) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : SmoothReference r t c) (heq : PointwiseReferenceEquation κ F f r e σ t)
    (hsol : EntropySolution ρ e F f κ σN t) :
    ∃ q w, ParticleVersion ρ q t ∧ CompactEntropySolution ρ w e F f κ σN t ∧
      ClosedEntropySolution q w e F f κ σN t ∧
      ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (r s) ≤
        FirstOrder.extendedUpper ρ r κ f t σ σN c s := by
  obtain ⟨w, hw, v, q, hv, _, _, hq, hclosed, _, hb, _⟩ := theorem1_closed hN ht hσ hσN hc e
    hk hd hF (hr.regularity ht.le) (hr.compactFlux ht hk hd e.orthonormal hF heq) hsol
  refine ⟨q, w, hq, hw, hclosed, fun s hs => ?_⟩
  rw [← hv.eq_of_continuous ht hr.smooth.continuous.continuousOn hv.agree hs]
  exact hb s hs

end JabinWang
