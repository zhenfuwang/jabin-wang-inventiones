import JabinWang.CanonicalRegularization
import JabinWang.PairTestLaw

/-!
# The distributional product on a two-particle marginal

The definition uses only the given marginal law and the canonical
smoothing of the kernel. A weighted displacement density in W¹,¹
ensures that every admissible smooth approximation has the same limit.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped Topology

variable {d N : ℕ}

def pairObservable (φ : ℝ → (Fin 2 → Cell d) → ℝ) (k : Cell d → ℝ)
    (y : ℝ × (Fin 2 → Cell d)) : ℝ :=
  φ y.1 y.2 * k (y.2 0 - y.2 1)

noncomputable def pairKernelAction (ν : Measure (ℝ × (Fin 2 → Cell d)))
    (φ : ℝ → (Fin 2 → Cell d) → ℝ) (κ : KernelDistribution d) (i : Fin d) : ℝ :=
  limUnder atTop (fun n => ∫ y, pairObservable φ (regularizedKernel κ n i) y ∂ν)

def PairKernelLimit (ν : Measure (ℝ × (Fin 2 → Cell d)))
    (φ : ℝ → (Fin 2 → Cell d) → ℝ) (κ : KernelDistribution d) : Prop :=
  ∀ L, SmoothKernelApproximation L κ → ∀ i,
    (∀ n, Integrable (pairObservable φ (L n i)) ν) ∧
    Tendsto (fun n => ∫ y, pairObservable φ (L n i) y ∂ν)
      atTop (𝓝 (pairKernelAction ν φ κ i))

variable {μ : Measure (ℝ × (Fin N → Cell d))} {ν : Measure (ℝ × (Fin 2 → Cell d))}
  {a : Fin 2 ↪ Fin N} {φ : ℝ → (Fin 2 → Cell d) → ℝ} {κ : KernelDistribution d}
  {H : Fin d → ℝ × (Fin N → Cell d) → ℝ} {p : Cell d → ℝ} {G : Fin d → Cell d → ℝ}

theorem measurable_pairObservable (hφ : Measurable (Function.uncurry φ))
    {k : Cell d → ℝ} (hk : Measurable k) : Measurable (pairObservable φ k) :=
  hφ.mul (hk.comp (show Measurable (fun y : ℝ × (Fin 2 → Cell d) => y.2 0 - y.2 1)
    by fun_prop))

namespace DisplacementTest

variable (h : DisplacementTest μ (fun z => z.2 (a 0) - z.2 (a 1)) (pairPull a φ) H p G)
    (hφ : Measurable (Function.uncurry φ)) (hν : MeasurePreserving (projectLabels a) μ ν)
include h hφ hν

theorem smooth_observable {K : Fin d → Cell d → ℝ} {i : Fin d} (hk : PeriodicTest (K i)) :
    Integrable (pairObservable φ (K i)) ν ∧
    sobolevAction (functionKernel K) i p = ∫ y, pairObservable φ (K i) y ∂ν := by
  have hm := measurable_pairObservable hφ hk.1.continuous.measurable
  obtain ⟨B, hb⟩ := hk.bounded
  refine ⟨(hν.integrable_comp hm.aestronglyMeasurable).mp ?_, ?_⟩
  · exact h.weight.mul_of_top_left (memLp_top_of_bound
      (hk.1.continuous.measurable.comp h.position).aestronglyMeasurable B
      (ae_of_all _ fun _ => hb _))
  · rw [← integral_preserving hν hm]
    exact (h.density.smooth_pair h.position h.weight hk.1.continuous.measurable
      hk.2 hb).limUnder_eq

theorem pair_convergence {L : ℕ → Fin d → Cell d → ℝ}
    (ha : SmoothKernelApproximation L κ) (i : Fin d) :
    Tendsto (fun n => ∫ y, pairObservable φ (L n i) y ∂ν)
      atTop (𝓝 (sobolevAction κ i p)) :=
  (ha.convergence.kernel.sobolev h.toTorusW11 i).congr' (Eventually.of_forall fun n =>
    (h.smooth_observable hφ hν (ha.smooth n i)).2)

theorem pair_limit (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    PairKernelLimit ν φ κ ∧ pairKernelAction ν φ κ = fun i => sobolevAction κ i p := by
  have he : pairKernelAction ν φ κ = fun i => sobolevAction κ i p :=
    funext fun i => (h.pair_convergence hφ hν (regularizedKernel_approximation hk hd) i).limUnder_eq
  refine ⟨?_, he⟩
  intro L ha i
  rw [he]
  exact ⟨fun n => (h.smooth_observable hφ hν (ha.smooth n i)).1, h.pair_convergence hφ hν ha i⟩

end DisplacementTest
end JabinWang
