import JabinWang.EssentialCluster

/-!
# Theorem 1 with both equations tested before the final time

The bound is valid almost everywhere for the input densities, on the
whole closed interval for selected representatives, and at any prescribed
weak trace. The local equation does not constrain an arbitrary redefinition
of the terminal density.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {p : (Fin N → Cell d) → ℝ} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t c σ σN s b : ℝ}

/-- The estimate on the original laws and on selected traces, including
a terminal cluster law. All essential cluster laws obey the same estimate. -/
structure FirstOrder.LocalEstimate (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (t σ σN c : ℝ) : Prop where
  ae : ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤
    FirstOrder.upper ρ r κ f t σ σN c s
  traces : ∃ v q, TraceReference v t c ∧ v 0 =ᵐ[volume] r 0 ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 t), v s =ᵐ[volume] r s) ∧
    AEEntropyBound ρ v t (FirstOrder.upper ρ r κ f t σ σN c) ∧
    ClosedTraces ρ q v t (FirstOrder.upper ρ r κ f t σ σN c)

theorem AEEntropyBound.cluster {B : ℝ → ℝ} (h : AEEntropyBound ρ v t B)
    (hv : TraceReference v t c) (hN : 0 < N) (hB : Continuous B) (hs : s ∈ Icc 0 t)
    (hpm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hc : EssentialCluster ρ p t s) : EntropyAt p (v s) (B s) := by
  obtain ⟨l, hl, hle, hlim⟩ := hc
  exact h.limit hv hN hB hs hle hpm hp hm (fun φ hφ => hlim φ hφ.1.continuous.measurable hφ.2.2)

/-- A continuous input reference equals the selected one at every point. -/
theorem TraceReference.eq_of_continuous (hv : TraceReference v t c) (ht : 0 < t)
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (ha : ∀ᵐ s ∂volume.restrict (Icc 0 t), v s =ᵐ[volume] r s) :
    EqOn v r (Icc 0 t) := by
  have he : ∀ᵐ s ∂volume.restrict (Icc 0 t), v s = r s := by
    filter_upwards [ha, ae_restrict_mem measurableSet_Icc] with s hs hst
    have hvc : Continuous (v s) :=
      hv.continuous.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hst, trivial⟩)
    have hrc : Continuous (r s) :=
      hr.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hst, trivial⟩)
    exact (Continuous.ae_eq_iff_eq volume hvc hrc).mp hs
  intro s hs
  funext x
  exact Measure.eqOn_Icc_of_ae_eq volume ht.ne (he.mono fun _ hu => congrFun hu x)
    (hv.continuous.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hu, trivial⟩))
    (hr.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hu, trivial⟩)) hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {F : Cell d → E}

/-- Local distributional formulation with a single finite exponent. -/
theorem theorem1_interior_of_exponent {S : Set ℝ}
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : InteriorEntropySolution ρ w e F f κ σN t) :
    FirstOrder.LocalEstimate ρ r κ f t σ σN c := by
  have ha := theorem1_interior_ae hN ht hσ hσN hc e hκ hκ' hF hr hp heq hsol
  have hu := theorem1_short hN ht hσ hσN hc e hκ hκ' hF hr hp heq hsol
  obtain ⟨q, hq⟩ := FirstOrder.interiorJoint ht (fun u h => (hu u h).1)
  have hd := (hr.data hp).1
  have hf := heq.extend ht.le le_rfl hd hκ hκ' e.orthonormal hF
  obtain ⟨M, v, Q, _, hv, _⟩ := hf.representative ht hd (kernelSplit_chosen hκ hκ') e.orthonormal hF
  have htr := hv.traceReference hc
  obtain ⟨C, hC⟩ := htr.logBound
  have hab : AEEntropyBound ρ v t (FirstOrder.upper ρ r κ f t σ σN c) := by
    filter_upwards [ha, hsol.entropy, hv.agree, ae_restrict_mem measurableSet_Icc]
      with s hs hi he hst
    rw [← particleEntropy_congr_reference (ρ s) he] at hs
    have hm := hsol.mass s hst
    exact ⟨ae_of_all _ (hsol.nonneg s), hm, integrable_product_log_ratio (hsol.nonneg s) hm hi
      (htr.pos hst) (htr.measurable hst) (hC s hst), hs⟩
  obtain ⟨q', hq'⟩ := hq.complete ht hN htr FirstOrder.upper_continuous hab
  exact ⟨ha, v, q', htr, hv.initial, hv.agree, hab, hq'⟩

/-- Theorem 1 from equations (2) and (6) in distributions, with time
tests compactly supported before t and inequality (8) almost everywhere.
No final-time assumption on the particle current is made. -/
theorem theorem1_interior
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : InteriorEntropySolution ρ w e F f κ σN t) :
    FirstOrder.LocalEstimate ρ r κ f t σ σN c :=
  theorem1_interior_of_exponent hN ht hσ hσN hc e hκ hκ' hF hr (referenceExponent_mem d) heq hsol

/-- All times of the supplied continuous representatives, including t. -/
theorem theorem1_interior_continuous
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : InteriorEntropySolution ρ w e F f κ σN t)
    (hrc : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (hρc : JointTraceContinuous ρ t) :
    ∀ s ∈ Icc 0 t, EntropyAt (ρ s) (r s) (FirstOrder.upper ρ r κ f t σ σN c s) := by
  obtain ⟨v, _, hv, _, ha, hb, _⟩ :=
    (theorem1_interior hN ht hσ hσN hc e hκ hκ' hF hr heq hsol).traces
  intro s hs
  haveI := traceFilter_neBot ht hs
  rw [← hv.eq_of_continuous ht hrc ha hs]
  exact hb.limit hv hN FirstOrder.upper_continuous hs (le_refl (traceFilter t s))
    hsol.measurable.of_uncurry_left (hsol.nonneg s) (hsol.mass s hs)
    (fun φ hφ => (hρc φ hφ s hs).tendsto.mono_left (traceFilter_le _ _))

end JabinWang
