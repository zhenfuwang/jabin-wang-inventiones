import JabinWang.InviscidHeatLimit
import JabinWang.InviscidPairLimit
import JabinWang.InviscidValueLimit

/-!
# Closure of the particle inequality for nonsmooth tests

The heat operator and the interaction may require distinct convergence
arguments. All remaining terms pass to the limit from a uniform bound
on the spatial gradient, including for unbounded external fields.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {σ τ t s L C B : ℝ}

structure TestingData (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ)
    (σ τ t : ℝ) : Prop where
  basis : Orthonormal ℝ e
  probability : ProbabilityData ρ t
  field : FieldCurrent ρ F t
  divergence : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    Integrable (totalDiv f D) (particleLaw (jointVolume N d) ρ s)
  slabs : ∀ᵐ s ∂volume.restrict (Icc 0 t), σ ≠ 0 → GradientSlab ρ w e s
  smooth : ∀ φ, Test φ → Admissible ρ w e F f K D σ τ t (smoothFields σ φ)

theorem EmpiricalSolution.testing (h : EmpiricalSolution ρ w e F f K D τ t)
    (hτ : 0 ≤ τ) (hσ : τ = 0 → σ = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hm : Measurable D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) (hf : FieldCurrent ρ F t) :
    TestingData ρ w e F f K D σ τ t := by
  refine ⟨he, h.toProbabilityData, hf, ?_, ?_, fun _ => h.smooth hτ hσ h0 he hF hm hb hz⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (totalDiv_integral h.toProbabilityData hs hF hm hb hz).1
  · rcases hτ.eq_or_lt with hq|hq
    · exact ae_of_all _ fun _ hn => (hn (hσ hq.symm)).elim
    exact (h.toEnergyPath.slabs h.gradient he hq h0).mono fun _ hs _ => hs

theorem PairCurrent.restrict (h : PairCurrent ρ K t) (hs : s ≤ t) : PairCurrent ρ K s :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h

theorem TestingData.restrict (h : TestingData ρ w e F f K D σ τ t) (hs : s ≤ t) :
    TestingData ρ w e F f K D σ τ s :=
  ⟨h.basis, probability_prefix h.probability hs,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h.field,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h.divergence,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h.slabs,
    fun φ hφ => (h.smooth φ hφ).restrict hs⟩

theorem split_rate (P : TestFields d) (z : ℝ × (Fin N → Cell d)) :
    evaluatedRate e F f K D σ τ P.heat P.grad z =
      movingSum N P.heat z + movingSum N (driftTest e F (τ * tilt σ τ ^ 2) P.grad) z +
        totalDiv f D z + pairTest K P.grad z := by
  rw [evaluatedRate, meanInteraction_div, totalDiv, pairDiv, pairTest]
  simp only [movingSum, driftTest, liftSum, sum_add_distrib, sum_sub_distrib]
  ring

theorem TestingData.limit (h : TestingData ρ w e F f K D σ τ t) (ht : 0 ≤ t)
    {P : TestFields d} {Q : ℕ → TestFields d}
    (ha : ∀ n, Admissible ρ w e F f K D σ τ t (Q n))
    (hv : ValueLimit (fun n => (Q n).value) P.value B t)
    (hg : GradientLimit (fun n => (Q n).grad) P.grad C t)
    (hk : PairLimit ρ K (fun n => (Q n).grad) P.grad t)
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), IntegralLimit (particleLaw (jointVolume N d) ρ s)
      (fun n => movingSum N (Q n).heat) (movingSum N P.heat)) :
    Admissible ρ w e F f K D σ τ t P := by
  refine Admissible.limit ha (hv.observe (left_mem_Icc.mpr ht) h.probability.initial.2) ?_ ?_
  · filter_upwards [h.probability.probability, ae_restrict_mem measurableSet_Icc] with s hp hs
    exact hv.observe hs hp.2
  · filter_upwards [h.field, h.divergence, hk, hb, ae_restrict_mem measurableSet_Icc]
      with s hf hd hi hu hs
    have hv' := hg.drift h.basis (τ * tilt σ τ ^ 2) h.probability hs hf
    have hr := ((hu.add hv').add (IntegralLimit.const hd)).add hi
    have hlim : IntegralLimit (particleLaw (jointVolume N d) ρ s)
        (fun n => evaluatedRate e F f K D σ τ (Q n).heat (Q n).grad)
        (evaluatedRate e F f K D σ τ P.heat P.grad) := by
      have he (R : TestFields d) := funext (split_rate (N := N) (e := e) (F := F)
        (f := f) (K := K) (D := D) (σ := σ) (τ := τ) R)
      simp only [he]
      exact hr
    exact ⟨hlim.limit, hlim.tendsto⟩

end JabinWang.Inviscid
