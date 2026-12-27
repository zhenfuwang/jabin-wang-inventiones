import JabinWang.InviscidConvergence
import JabinWang.InviscidSmoothLog
import JabinWang.PeriodicParts

/-!
# The weak Laplacian of a smooth empirical test

The trace of the spatial Hessian agrees with the distributional
divergence used to pass to the limit in the diffusion term.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ENNReal

variable {N d : ℕ} {φ : ℝ × Cell d → ℝ} {t C : ℝ}

theorem Test.slice (h : Test φ) (q : ℝ) : PeriodicTest (fun x => φ (q, x)) :=
  ⟨h.smooth.comp (contDiff_const.prodMk contDiff_id),
    fun b x => by simpa using h.periodic b (q, x)⟩

theorem Test.divergence (h : Test φ) (q : ℝ) :
    CellDivergence (testGradient φ q) (fun x => testLap φ (q, x)) := by
  have hd (j) := ((h.derivative j).derivative j).slice q
  refine ⟨fun j => ((h.derivative j).slice q).1.continuous.measurable,
    Finset.measurable_sum _ (fun j _ => (hd j).1.continuous.measurable),
    fun j => ((h.derivative j).slice q).memLp_top_cell,
    integrable_finset_sum _ (fun j _ => (hd j).memLp_top_cell.integrable le_top), ?_⟩
  intro ψ hψ
  have hi (j) (_ : j ∈ Finset.univ) :=
    hψ.integrable_mul_right ((hd j).memLp_top_cell.integrable le_top)
  unfold testLap
  simp only [Finset.sum_mul]
  erw [integral_finset_sum Finset.univ hi, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he := ((h.derivative j).slice q).parts hψ j
  rw [← (h.derivative j).partial q j] at he
  exact he

theorem Test.path (h : Test φ) (hg : RegularGradient (testGradient φ) C t) :
    DivergencePath (testGradient φ) (testLap φ) C t :=
  ⟨hg.measurable, hg.bound, ae_of_all _ h.divergence⟩

theorem Test.lap_integrable (h : Test φ) {μ : Measure (ℝ × (Fin N → Cell d))}
    [IsFiniteMeasure μ] (ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t) (i : Fin N) :
    Integrable (testLap φ ∘ timePosition i) μ :=
  integrable_finset_sum univ fun j _ =>
    (((h.derivative j).derivative j).top ht i).integrable le_top

end JabinWang.Inviscid
