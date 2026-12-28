import JabinWang.ComparisonSlab
import JabinWang.ComparisonCenter
import JabinWang.KernelEquations

/-!
# Centering the regularized interaction independently of the particle velocity
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

/-- Only the current of the ordinary field and the weak spatial gradient
of the law are used in this identity. -/
theorem Slab.centering (h : Slab q w e F f κ W U τ t) (hr : Profile r c G) :
    let P := fields W U r
    let R := velocityData W U r e F f
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ S, (torusTests N e).admissible S →
      kernelParticleDrift (particleLaw (Measure.pi fun _ => torusVolume d) q s) F κ e S =
        particleDrift (torusVolume d) q r P e (densityScore q w) R (torusTests N e) s S := by
  intro P R
  obtain ⟨M,Q,hs,hv⟩ := hr.representative h.positive W U e F f
  have hg := hr.grad W U
  have ht := h.testing
  have hk := h.split.particle_equations (F := F) ht.measurable ht.nonneg ht.mass h.basis
    ht.fisher ht.gradient
  have hW (s) : (P s).V = translatedMatrix W := rfl
  have hU (s) : (P s).U = fun j x y => U j (x - y) := rfl
  have hR (a x) : R.drift a x = F x + meanVelocity W U r P e a x := rfl
  filter_upwards [hk,h.current,ae_restrict_mem measurableSet_Icc] with s ha hi hst
  intro S hS
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  haveI := h.probability.spacetime_finite hst.2
  have hx : RowReference (particleLaw m q s) r P M := by
    refine ⟨hs.measurable,hg,?_,?_⟩
    · exact particleLaw_ae_first (p := fun a => SpatialSobolev (r a) (P a) M) q hst hs.spatial
    · exact particleLaw_ae_first (p := fun a => ∀ᵐ x ∂volume, 0 ≤ r a x) q hst
        (hs.lower.mono fun _ hl => hl.mono fun _ hy => hr.positive.le.trans hy)
  have hf := (h.finite s hst).fisher.gradient hst ht.measurable ht.nonneg ht.mass
    h.basis ht.gradient
  obtain ⟨hu,hw⟩ := hf.score ht.measurable ht.nonneg
  obtain ⟨hj,hH,hc⟩ := hw.weightedTests hu h.basis (particleLaw_time m q s) hS
  exact (ha.2.1 S hS).trans (hx.centering (R := R) (T := S) h.split hW hU hR hi
    (hv.rowApproximation h.positive hst hs.measurable hg (hr.time_integrable t)) hj hH hc).symm

end RoughReference

end JabinWang
