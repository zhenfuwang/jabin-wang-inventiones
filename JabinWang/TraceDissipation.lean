import JabinWang.ClosedProduction

/-!
# Inequality (8) at traces of the joint law

The entropy bound passes to any weak cluster law of good times.
The other terms of (8) are continuous through the final time, so
the same inequality holds at each selected trace. The argument is
independent of the reference equation.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {p : (Fin N → Cell d) → ℝ} {t s : ℝ}

theorem EssentialCluster.congr (h : EssentialCluster ρ p t s)
    (ha : ∀ᵐ u ∂volume.restrict (Icc 0 t), ρ u =ᵐ[Measure.pi (fun _ => torusVolume d)] q u) :
    EssentialCluster q p t s := by
  obtain ⟨l, hl, hle, hlim⟩ := h
  refine ⟨l, hl, hle, fun φ hφ hb => (hlim φ hφ hb).congr' ?_⟩
  filter_upwards [ha.filter_mono (hle.trans inf_le_right)] with u hu
  exact integral_congr_ae (hu.mul (ae_eq_refl φ))

/-- Lower semicontinuity of the absolute entropy along an essential
cluster filter, with a bound continuous only on the time interval. -/
theorem EssentialCluster.entropy {B : ℝ → ℝ} (h : EssentialCluster ρ p t s)
    (hs : s ∈ Icc 0 t) (hB : ContinuousOn B (Icc 0 t)) (hm : Measurable p)
    (hp : ∀ x, 0 ≤ p x) (hmass : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (ha : ∀ᵐ u ∂volume.restrict (Icc 0 t),
      (∀ x, 0 ≤ ρ u x) ∧ (∫ x, ρ u x ∂Measure.pi fun _ => torusVolume d) = 1 ∧
      Integrable (fun x => ρ u x * Real.log (ρ u x)) (Measure.pi fun _ => torusVolume d) ∧
      logPairing (Measure.pi fun _ => torusVolume d) (ρ u) (ρ u) ≤ B u) :
    Integrable (fun x => p x * Real.log (p x)) (Measure.pi fun _ => torusVolume d) ∧
    logPairing (Measure.pi fun _ => torusVolume d) p p ≤ B s := by
  obtain ⟨l, hl, hle, hlim⟩ := h
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have h1 : (∫ _ : Fin N → Cell d, (1 : ℝ) ∂m) = 1 := by simp [m]
  have hb : ∀ φ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      entropyTest m p (fun _ => 1) φ ≤ B s := by
    intro φ hφ hc
    have htest := ((hlim φ hφ hc).add_const 1).sub_const (∫ x, 1 * Real.exp (φ x) ∂m)
    refine le_of_tendsto_of_tendsto htest
      ((hB s hs).tendsto.mono_left (hle.trans (traceFilter_le t s))) ?_
    filter_upwards [ha.filter_mono (hle.trans inf_le_right)] with u hu
    have hq : ∀ᵐ _ ∂m, (0 : ℝ) < 1 := ae_of_all _ fun _ => one_pos
    have he := entropyTest_le (ae_of_all _ hu.1) (q := fun _ => 1) hq hu.2.1 h1
      (by simpa only [div_one] using hu.2.2.1) hφ hc
    simp only [div_one] at he
    exact he.trans hu.2.2.2
  simpa only [logPairing, div_one, m] using entropy_of_test_bound (ae_of_all _ hp)
    (ae_of_all _ fun _ => one_pos) hmass h1 hm measurable_const hb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {K σN : ℝ}

/-- Every trace selected from good times satisfies the full inequality.
The coefficient of the Fisher integral remains σN. -/
theorem InteriorEntropySolution.dissipation_at (h : InteriorEntropySolution ρ w e F f κ σN t)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    (hf : FisherData ρ w t) (hs : s ∈ Icc 0 t) (ha : EssentialCluster ρ (ρ s) t s) :
    Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d) ∧
    KernelDissipation ρ w f κ σN s := by
  rw [kernelDissipation_iff_ceiling h.measurable h.nonneg]
  refine ha.entropy hs (h.testing.continuousOn_ceiling (hs.1.trans hs.2) he hk hF hf σN)
    h.measurable.of_uncurry_left (h.nonneg s) (h.mass s hs) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.entropy, h.dissipation] with u hu hi hd
  exact ⟨h.nonneg u, h.mass u hu, hi, (kernelDissipation_iff_ceiling h.measurable h.nonneg).mp hd⟩

end JabinWang
