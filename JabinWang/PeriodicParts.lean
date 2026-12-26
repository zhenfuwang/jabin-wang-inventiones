import JabinWang.PeriodicColumn
import JabinWang.PeriodicCalculus

/-!
# Integration by parts for periodic Sobolev data

A weak derivative on the cover can be tested against a smooth periodic
function on the unit cell. Mollification preserves both the period and
the derivative identity, and strong L¹ convergence passes to the limit.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ} {f g ψ : Cell d → ℝ} {M : ℝ} {j : Fin d}

theorem PeriodicTest.memLp_top_cell (hψ : PeriodicTest ψ) : MemLp ψ ∞ (torusVolume d) := by
  obtain ⟨B, hb⟩ := hψ.bounded
  exact memLp_top_of_bound hψ.1.continuous.aestronglyMeasurable B (ae_of_all _ hb)

theorem PeriodicTest.integrable_mul_right (hψ : PeriodicTest ψ)
    (hf : Integrable f (torusVolume d)) : Integrable (fun x => f x * ψ x) (torusVolume d) := by
  simpa only [mul_comm] using hf.bdd_mul hψ.1.continuous.aestronglyMeasurable hψ.bounded

/-- Integration by parts for two smooth periodic functions on the unit cell. -/
theorem PeriodicTest.parts (hf : PeriodicTest f) (hψ : PeriodicTest ψ) (j : Fin d) :
    (∫ x, cellPartial j f x * ψ x ∂torusVolume d) =
      -(∫ x, f x * cellPartial j ψ x ∂torusVolume d) := by
  have hprod : PeriodicTest (fun x => f x * ψ x) :=
    ⟨hf.1.mul hψ.1, fun b x => by simp only [hf.2 b x, hψ.2 b x]⟩
  have he : cellPartial j (fun x => f x * ψ x) =
      fun x => cellPartial j f x * ψ x + f x * cellPartial j ψ x := by
    funext x
    simp only [cellPartial, fderiv_fun_mul (hf.1.differentiable (by simp) x)
      (hψ.1.differentiable (by simp) x), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have h := hprod.integral_partial j
  rw [he, integral_add (hψ.integrable_mul_right (hf.partial j).integrable)
    ((hψ.partial j).integrable_mul_right hf.integrable)] at h
  exact eq_neg_of_add_eq_zero_left h

theorem weak_partial_cell (hf : CellLp f M) (hg : CellLp g M)
    (hw : WeakPartial volume f g (Pi.single j 1)) (hψ : PeriodicTest ψ) :
    (∫ x, g x * ψ x ∂torusVolume d) = -(∫ x, f x * cellPartial j ψ x ∂torusVolume d) := by
  have ht (n : ℕ) : PeriodicTest (smoothSeq volume f n) :=
    ⟨smoothSeq_smooth hf.local n, fun b => smoothSeq_periodic (hf.periodic b) n⟩
  have hder (n : ℕ) : cellPartial j (smoothSeq volume f n) = smoothSeq volume g n :=
    funext (hw.smoothSeq hf.local n)
  have hl := ((smoothSeq_torus_L1 hg.local).smul_of_bounded hψ.memLp_top_cell).integral
  have hr := ((smoothSeq_torus_L1 hf.local).smul_of_bounded
    (hψ.partial j).memLp_top_cell).integral.neg
  simp only [mul_comm (g _), mul_comm (f _)]
  refine tendsto_nhds_unique_of_eventuallyEq hl hr (Eventually.of_forall fun n => ?_)
  have he := PeriodicTest.parts (ht n) hψ j
  rw [hder] at he
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using he

theorem SpatialSobolev.diffusion_pairing {D : InteractionFields (Cell d) d}
    (h : SpatialSobolev f D M) (hψ : PeriodicTest ψ) (j : Fin d) :
    (∫ x, f x * cellPartial j (cellPartial j ψ) x ∂torusVolume d) =
      ∫ x, D.hess (finProdFinEquiv (j, j)) x * ψ x ∂torusVolume d := by
  have h2 := h.weak.2 (finProdFinEquiv (j, j))
  simp only [Equiv.symm_apply_apply] at h2
  rw [weak_partial_cell (h.grad j) (h.hess _) h2 hψ,
    weak_partial_cell h.density (h.grad j) (h.weak.1 j) (hψ.partial j), neg_neg]

end JabinWang
