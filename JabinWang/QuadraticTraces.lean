import JabinWang.QuadraticSlab
import JabinWang.Theorem1Closed

/-!
# Quadratic viscosity error on the closed interval

The particle equation is local at the right endpoint. Use the same
coefficient on each smaller interval, then close the estimate along
a terminal cluster of the original laws.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c θ : ℝ} {S : Set ℝ}

namespace FirstOrder

noncomputable def quadraticUpper (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (t θ σ σN c : ℝ) : ℝ → ℝ :=
  let G := size r t
  shiftedUpper N (particleEntropy (torusVolume d) (ρ 0) (r 0))
    (quadraticGrowth κ θ c G) (viscosityRate σ σN (d * (G / c)))

theorem quadratic_traces (hN : 0 < N) (ht : 0 < t) (hθ : 0 < θ) (hσN : θ ≤ σN)
    (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : InteriorEntropySolution ρ w e F f κ σN t) (hv : ReferenceVersion r v t c) :
    ∃ q, ClosedTraces ρ q v t (quadraticUpper ρ r κ t θ σ σN c) := by
  have hk' := kernelSplit_chosen hk hd
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have h := (hr.data hp).1
  obtain ⟨M, hM, hs⟩ := h.slab ht.le (heq.extend ht.le le_rfl h hk hd e.orthonormal hF) 0 0
  have hshort (u) (hu : u ∈ Ioo 0 t) := quadratic_slab hN hu.1 hθ hσN hc e hk hd hF
    (hr.restrict hu.2.le) hp (heq.spaceTime hu.1 hu.2.le hr hp hk hd e.orthonormal hF)
    (hsol.restrict hu.1.le hu.2 e.orthonormal hn hk' hF.distributional.externalField.measurable)
    (size_mono hM hs hu.2.le)
  obtain ⟨p, hj⟩ := InteriorJoint.of_local ht (fun u hu => (hshort u hu).2)
  let B := quadraticUpper ρ r κ t θ σ σN c
  have ha : ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤ B s :=
    ae_Icc_of_interior (fun u hu => (hshort u hu).1)
  obtain ⟨C, hC⟩ := hv.logBound
  have hb : AEEntropyBound ρ v t B := by
    filter_upwards [ha, hsol.entropy, hv.agree, ae_restrict_mem measurableSet_Icc]
      with s hbound hi he hst
    rw [← particleEntropy_congr_reference (ρ s) he] at hbound
    have hm := hsol.mass s hst
    exact ⟨ae_of_all _ (hsol.nonneg s), hm, integrable_product_log_ratio (hsol.nonneg s) hm hi
      (hv.pos hst) (hv.measurable hst) (hC s hst), hbound⟩
  exact hj.complete ht hN hv.toTraceReference (shiftedUpper_continuous _ _ _ _) hb

end FirstOrder

theorem ParticleVersion.quadraticUpper (h : ParticleVersion ρ q t) (r : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (θ σ σN c : ℝ) :
    FirstOrder.quadraticUpper ρ r κ t θ σ σN c = FirstOrder.quadraticUpper q r κ t θ σ σN c := by
  have hi : particleEntropy (torusVolume d) (ρ 0) (r 0) =
      particleEntropy (torusVolume d) (q 0) (r 0) := by
    refine congrArg (· / (N : ℝ)) (integral_congr_ae ?_)
    filter_upwards [h.initial] with x hx
    simp only [hx]
  unfold FirstOrder.quadraticUpper
  rw [hi]

theorem CompactEntropySolution.quadratic_traces (hN : 0 < N) (ht : 0 < t) (hθ : 0 < θ)
    (hσN : θ ≤ σN) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : CompactEntropySolution ρ w e F f κ σN t) (hv : ReferenceVersion r v t c)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞) :
    ∃ q, ParticleVersion ρ q t ∧ ClosedEntropySolution q w e F f κ σN t ∧
      ClosedTraces ρ q v t (FirstOrder.quadraticUpper ρ r κ t θ σ σN c) := by
  have hpos := hθ.trans_le hσN
  have ha := (hv.initial_kl ht.le hN hsol.toProbabilityData).1.mp h0
  have hw := hsol.finite ht hpos e hk hd hF.measurable ha
  obtain ⟨p, hvp, hpart⟩ := (weakEntropySolution_iff ht.le e.orthonormal).mp hw
  obtain ⟨q, htr⟩ := FirstOrder.quadratic_traces hN ht hθ hσN hc e hk hd hF hr hp heq hpart hv
  rw [← hvp.quadraticUpper] at htr
  have htq := hvp.symm.closed htr
  have hq := htq.version hsol.measurable
  exact ⟨q, hq, hsol.closed ht hpos e hk hd hF hq htq.nonneg htq.mass
    (fun _ _ hs => htq.essential hs), htq⟩

end JabinWang
