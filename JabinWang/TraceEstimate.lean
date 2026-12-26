import JabinWang.InteriorEstimate

/-!
# Entropy estimates for joint limits

The variational characterization passes the estimate to any limit of the
joint law against smooth periodic observables. No entropy integrability is
assumed at the limiting time. The limit may be one-sided.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology

variable {d N : ℕ} {t c s b : ℝ} {r v : ℝ → Cell d → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {p : (Fin N → Cell d) → ℝ}
  {B : ℝ → ℝ} {l : Filter ℝ}

/-- Mass, positivity and continuity of the reference on a closed slab. -/
structure TraceReference (v : ℝ → Cell d → ℝ) (t c : ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry v) (Icc 0 t ×ˢ univ)
  positive : 0 < c
  density : ∀ s ∈ Icc 0 t, (∀ x, c ≤ v s x) ∧ (∫ x, v s x ∂torusVolume d) = 1
  logBound : ∃ C, ∀ s ∈ Icc 0 t, ∀ x, ‖Real.log (v s x)‖ ≤ C
  joint : Measurable (Function.uncurry v)
  periodic : ∀ s ∈ Icc 0 t, ∀ b : Fin d → ℤ, Function.Periodic (v s) (fun j => (b j : ℝ))
  lipschitz : ∃ L, ∀ s ∈ Icc 0 t, ∀ x y, dist (v s x) (v s y) ≤ L * dist x y

theorem SobolevReference.traceReference {E : Type*} {P Q : ℝ → InteractionFields (Cell d) d}
    {R : ReferenceEquation (Cell d) E} {M : ℝ}
    (h : SobolevReference r v P Q R t c M) (hc : 0 < c) :
    TraceReference v t c := by
  obtain ⟨C, hC⟩ := h.slab.bounded
  refine ⟨h.slab.continuous, hc, h.density, ⟨max (-Real.log c) (Real.log C), ?_⟩,
    h.slab.measurable, h.slab.periodic, _, h.lipschitz⟩
  intro s hs x
  have hlo := (h.density s hs).1 x
  have hhi := (Real.le_norm_self _).trans (hC s hs x)
  rw [Real.norm_eq_abs, abs_le, neg_le]
  exact ⟨(neg_le_neg (Real.log_le_log hc hlo)).trans (le_max_left _ _),
    (Real.log_le_log (hc.trans_le hlo) hhi).trans (le_max_right _ _)⟩

namespace TraceReference

theorem pos (h : TraceReference v t c) (hs : s ∈ Icc 0 t) (x : Cell d) : 0 < v s x :=
  h.positive.trans_le ((h.density s hs).1 x)

theorem measurable (h : TraceReference v t c) (hs : s ∈ Icc 0 t) : Measurable (v s) :=
  (h.continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨hs, trivial⟩)).measurable

theorem prod_pos (h : TraceReference v t c) (hs : s ∈ Icc 0 t) (x : Fin N → Cell d) :
    0 < productDensity N (v s) x :=
  Finset.prod_pos fun i _ => h.pos hs (x i)

/-- The nonlinear term of each dual test is continuous up to both endpoints. -/
theorem exp_continuous (h : TraceReference v t c) (ht : 0 ≤ t)
    {φ : (Fin N → Cell d) → ℝ} (hφ : JointPeriodicTest φ) :
    ContinuousOn (fun s => ∫ x, productDensity N (v s) x * Real.exp (φ x)
      ∂Measure.pi fun _ => torusVolume d) (Icc 0 t) := by
  let τ := fun s : ℝ => min t (max 0 s)
  have hτ (s) : τ s ∈ Icc 0 t := ⟨le_min ht (le_max_left _ _), min_le_left _ _⟩
  let v' := fun s => v (τ s)
  obtain ⟨C, hC⟩ := h.logBound
  have hc : Continuous (fun z : ℝ × Cell d => Real.log (v' z.1 z.2)) :=
    (h.continuous.log fun z hz => (h.pos hz.1 z.2).ne').comp_continuous
      (f := fun z : ℝ × Cell d => (τ z.1, z.2)) (by unfold τ; fun_prop)
      (fun z => ⟨hτ z.1, trivial⟩)
  refine (continuousOn_product_exp_test (torusVolume d) (r := v') (t := t)
    (fun s _ => ⟨h.pos (hτ s), h.measurable (hτ s)⟩) hc
    (fun z => hC _ (hτ z.1) z.2) hφ.1.continuous.measurable hφ.2.2).congr ?_
  intro s hs
  simp only [v', τ, max_eq_right hs.1, min_eq_right hs.2]

end TraceReference

/-- Finiteness is explicit, since the real-valued integral alone would
return zero for a nonintegrable log ratio. -/
structure EntropyAt (p : (Fin N → Cell d) → ℝ) (a : Cell d → ℝ) (b : ℝ) : Prop where
  integrable : Integrable (fun x => p x * Real.log (p x / productDensity N a x))
    (Measure.pi fun _ => torusVolume d)
  bound : particleEntropy (torusVolume d) p a ≤ b

theorem EntropyAt.test (h : EntropyAt p (v s) b) (hN : 0 < N)
    (hv : TraceReference v t c) (hs : s ∈ Icc 0 t)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    {φ} (hφ : JointPeriodicTest φ) :
    entropyTest (Measure.pi fun _ => torusVolume d) p (productDensity N (v s)) φ ≤ b * N :=
  (entropyTest_le hp (ae_of_all _ (hv.prod_pos hs)) hm
    (integral_productDensity N (hv.density s hs).2) h.integrable hφ.1.continuous.measurable
    hφ.2.2).trans ((div_le_iff₀ (Nat.cast_pos.mpr hN)).mp h.bound)

theorem TraceReference.of_tests (hv : TraceReference v t c) (hN : 0 < N)
    (hs : s ∈ Icc 0 t) (hpm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (h : ∀ φ, JointPeriodicTest φ →
      entropyTest (Measure.pi fun _ => torusVolume d) p (productDensity N (v s)) φ ≤ b * N) :
    EntropyAt p (v s) b := by
  obtain ⟨hi, hb⟩ := entropy_of_periodic_test_bound hp (hv.prod_pos hs) hm
    (integral_productDensity N (hv.density s hs).2) hpm
    (measurable_productDensity N (hv.measurable hs)) h
  exact ⟨hi, (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr hb⟩

/-- One joint limit as detected by smooth tests. -/
def JointConvergence (ρ : ℝ → (Fin N → Cell d) → ℝ) (p : (Fin N → Cell d) → ℝ)
    (l : Filter ℝ) : Prop :=
  ∀ φ, JointPeriodicTest φ →
    Tendsto (fun u => ∫ x, ρ u x * φ x ∂Measure.pi (fun _ => torusVolume d)) l
      (𝓝 (∫ x, p x * φ x ∂Measure.pi (fun _ => torusVolume d)))

/-- The entropy inequality passes to every joint limit. The scalar
majorant need only converge along the same filter. -/
theorem TraceReference.limit [l.NeBot] (hv : TraceReference v t c) (hN : 0 < N)
    (hs : s ∈ Icc 0 t) (hl : l ≤ 𝓝[Icc 0 t] s)
    (hpm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hc : JointConvergence ρ p l) (hB : Tendsto B l (𝓝 b))
    (h : ∀ᶠ u in l, (∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ ρ u x) ∧
      (∫ x, ρ u x ∂Measure.pi fun _ => torusVolume d) = 1 ∧ EntropyAt (ρ u) (v u) (B u)) :
    EntropyAt p (v s) b := by
  refine hv.of_tests hN hs hpm hp hm fun φ hφ => ?_
  have he := (hv.exp_continuous (hs.1.trans hs.2) hφ s hs).tendsto.mono_left hl
  refine le_of_tendsto_of_tendsto (((hc φ hφ).add_const 1).sub he)
    (hB.mul_const (N : ℝ)) ?_
  filter_upwards [h, (show ∀ᶠ u in l, u ∈ Icc 0 t from hl self_mem_nhdsWithin)]
    with u hu hut
  exact hu.2.2.test hN hv hut hu.1 hu.2.1 hφ

end JabinWang
