import JabinWang.InviscidJointSource
import JabinWang.InviscidVersion

/-!
# Setwise traces for Theorem 2

Select particle densities before introducing any comparison solution.
A joint weak balance gives the interior traces. At the last time an
essential cluster suffices and no global integrability of the field
current is imposed.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {τ t A L s : ℝ}

theorem ParticleEquation.joint_balance (h : ParticleEquation ρ e F K τ t)
    (hp : ProbabilityData ρ t) (he : Orthonormal ℝ e)
    (hm : ∀ j, Measurable (K j)) (hs : s ∈ Ioo 0 t) :
    JointWeakBalance ρ s := by
  intro ψ hψ
  let φ := fun z : ℝ × (Fin N → Cell d) => ψ z.2
  have hφ : MovingConfiguration φ := ⟨hψ.1.comp contDiff_snd, fun _ => hψ.2.1⟩
  obtain ⟨g, hg⟩ := h.source hp he hm hφ
  have hst : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
  haveI := hp.spacetime_finite hs.2.le
  have hi := (hp.spacetime_integral hst
    (continuous_particle_integrable hφ.smooth.continuous)).2
  have hj := (hp.spacetime_integral hst (hg.integrable_prefix hs)).2
  let a := fun u => ∫ x, ρ u x * g (u, x) ∂jointVolume N d
  have hb := hg.balance hp (hs.1.trans hs.2).le hφ
  exact ⟨fun v => ∫ u in (0 : ℝ)..v, a u, hi, a, hj, ae_of_all _ fun _ => rfl,
    fun _ => hb.extend hs.1.le hs.2.le hi hj⟩

theorem WeakSolution.traces (h : WeakSolution ρ w e F f K D A τ t)
    (hN : 0 < N) (hd : 0 < d) (ht : 0 < t) (hτ : 0 ≤ τ)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : EssentialKernel K D A L)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    ∃ q B, ClosedTraces ρ q (fun _ _ => 1) t (fun _ => B) := by
  obtain ⟨p, hv, hp, hm⟩ := h.toProbabilityData.version
  have hw := h.congr hv
  have h0' : absoluteKL (jointVolume N d) (p 0) ≠ ∞ := by
    unfold absoluteKL jointVolume
    rw [← densityKL_congr hv.initial (ae_eq_refl _)]
    exact h0
  have hu := hw.toEnergyPath.uniform hd hτ hF hk h0'
  obtain ⟨J, H, hn⟩ := hk.normalize hd
  have hq := (hw.normalize he hn).equation
  have hex : ∃ q, InteriorJoint p q t := by
    refine InteriorJoint.of_local ht fun u hus => ?_
    have hb := hq.joint_balance hw.toProbabilityData he hn.kernel.measurable hus
    exact hb.jointLimit hus.1 hv.measurable' hp (fun s _ => hm s) (hu.restrict hus.2.le)
  obtain ⟨q, hj⟩ := hex
  obtain ⟨B, hB⟩ := hu
  have ha : AEEntropyBound p (fun _ _ => 1) t (fun _ => B / N) := by
    filter_upwards [hB] with s hs
    refine ⟨ae_of_all _ (hp s), hm s, ?_, ?_⟩
    · simpa [productDensity] using hs.1
    · simpa [particleEntropy, normalizedRelativeEntropy, productDensity] using
        div_le_div_of_nonneg_right hs.2 (Nat.cast_nonneg N)
  obtain ⟨q', hq'⟩ := hj.complete ht hN (uniformTraceReference d t) continuous_const ha
  exact ⟨q', B / N, hv.symm.closed hq'⟩

end JabinWang.Inviscid
