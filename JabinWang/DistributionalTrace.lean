import JabinWang.EntropyTraces
import JabinWang.WeakTimeBalance

/-!
# Continuous traces of individual test pairings

For each fixed smooth test on the joint torus, the distributional time
equation selects a continuous scalar trace. The entropy inequality passes
to that trace at every endpoint. This construction does not presume a
joint density representing all the traces at exceptional times.
-/

namespace JabinWang
open MeasureTheory Set

variable {p A p' : ℝ → ℝ} {t : ℝ}

/-- The continuous representative of one pairing, with the prescribed
initial value and the primitive of its integrable source. -/
structure DistributionalTrace (p A p' : ℝ → ℝ) (t : ℝ) : Prop where
  continuous : ContinuousOn p' (Icc 0 t)
  agree : p' =ᵐ[volume.restrict (Icc 0 t)] p
  initial : p' 0 = p 0
  primitive : ∃ w : ℝ → ℝ, IntervalIntegrable w volume 0 t ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 t), A s = ∫ q in (0 : ℝ)..s, w q) ∧
    ∀ s ∈ Icc 0 t, p' s = p 0 + ∫ q in (0 : ℝ)..s, w q

/-- Uniqueness holds on the closed interval, even among representatives
for which the primitive formula has not been established. -/
theorem DistributionalTrace.unique (h : DistributionalTrace p A p' t) (ht : 0 < t)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 t)) (heq : g =ᵐ[volume.restrict (Icc 0 t)] p) :
    EqOn g p' (Icc 0 t) :=
  Measure.eqOn_Icc_of_ae_eq volume ht.ne (heq.trans h.agree.symm) hg h.continuous

/-- The weak time balance recovers a continuous trace from the source,
without assuming that the original pairing is continuous. -/
theorem WeakTimeBalance.exists_trace (h : WeakTimeBalance p A t) (ht : 0 ≤ t) :
    ∃ p', DistributionalTrace p A p' t := by
  have heq := h.endpoints ht
  obtain ⟨_, w, hw, hA, _⟩ := h
  have hc := intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  refine ⟨fun s => p 0 + ∫ q in (0 : ℝ)..s, w q, continuousOn_const.add hc, ?_,
    by simp, w, hw, hA, fun _ _ => rfl⟩
  filter_upwards [heq, hA] with s hs ha
  rw [← ha, ← hs, add_sub_cancel]

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {φ : (Fin N → Cell d) → ℝ} {B : ℝ → ℝ}

/-- Each continuous trace satisfies the unnormalized dual estimate
at all times. The exceptional set may depend on the spatial test. -/
theorem DistributionalTrace.entropyTest_le
    (h : DistributionalTrace (fun s => ∫ x, ρ s x * φ x ∂Measure.pi (fun _ => torusVolume d))
      A p' t)
    (hφ : JointPeriodicTest φ) (hN : 0 < N) (ht : 0 < t) (hB : ContinuousOn B (Icc 0 t))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (href : ∀ s ∈ Icc 0 t,
      (∀ y, 0 < r s y) ∧ Measurable (r s) ∧ (∫ y, r s y ∂torusVolume d) = 1)
    (hlog : Continuous (fun z : ℝ × Cell d => Real.log (r z.1 z.2)))
    (hb : ∃ C, ∀ z : ℝ × Cell d, ‖Real.log (r z.1 z.2)‖ ≤ C)
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d))
    (hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤ B s) :
    ∀ s ∈ Icc 0 t, p' s + 1 - (∫ x, productDensity N (r s) x * Real.exp (φ x)
      ∂Measure.pi (fun _ => torusVolume d)) ≤ B s * N := by
  obtain ⟨C, hC⟩ := hb
  have hc := continuousOn_product_exp_test (torusVolume d)
    (fun s hs => ⟨(href s hs).1, (href s hs).2.1⟩)
    hlog hC hφ.1.continuous.measurable hφ.2.2
  refine le_of_ae_le_Icc ht ((h.continuous.add continuousOn_const).sub hc).lowerSemicontinuousOn
    (hB.mul continuousOn_const) ?_
  filter_upwards [h.agree, ae_restrict_mem measurableSet_Icc, hi, hae] with s hs hst hfin hle
  obtain ⟨hr, hm, hr1⟩ := href s hst
  have hpos (x : Fin N → Cell d) : 0 < productDensity N (r s) x :=
    Finset.prod_pos fun i _ => hr (x i)
  have hratio := integrable_product_log_ratio (hp s) (hmass s hst) hfin hr hm (fun y => hC (s, y))
  rw [hs]
  exact (JabinWang.entropyTest_le (ae_of_all _ (hp s)) (ae_of_all _ hpos) (hmass s hst)
    (integral_productDensity N hr1) hratio hφ.1.continuous.measurable hφ.2.2).trans
    ((div_le_iff₀ (Nat.cast_pos.mpr hN)).mp hle)

end JabinWang
