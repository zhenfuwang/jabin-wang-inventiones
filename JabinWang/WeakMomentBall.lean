import JabinWang.HilbertCluster
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Closure of moment bounds under weak convergence in real L²
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace SobolevTrace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p A : ℝ≥0∞}

/-- A uniform extended norm bound passes to the almost everywhere limit. -/
theorem bound_of_tendsto {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (ha : ∀ n, eLpNorm (f n) p μ ≤ A)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    eLpNorm g p μ ≤ A := by
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hf g ht).trans ?_
  exact liminf_le_of_le (h := fun _ h => let ⟨n, hn⟩ := h.exists; hn.trans (ha n))

/-- This subset of L² is closed in the norm topology, also for p = ∞. -/
theorem closed_ball (μ : Measure X) (p A : ℝ≥0∞) :
    IsClosed {u : Lp ℝ 2 μ | eLpNorm u p μ ≤ A} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf ht
  obtain ⟨n, _, hn⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  exact bound_of_tendsto (f := fun i => f (n i))
    (fun i => (Lp.memLp (f (n i))).1) (fun i => hf (n i)) hn

theorem convex_ball (μ : Measure X) (hp : 1 ≤ p) (A : ℝ≥0∞) :
    Convex ℝ {u : Lp ℝ 2 μ | eLpNorm u p μ ≤ A} := by
  intro u hu v hv a b ha hb hab
  change eLpNorm u p μ ≤ A at hu
  change eLpNorm v p μ ≤ A at hv
  change eLpNorm (⇑(a • u + b • v)) p μ ≤ A
  rw [eLpNorm_congr_ae (Lp.coeFn_add _ _)]
  refine (eLpNorm_add_le (Lp.memLp (a • u)).1 (Lp.memLp (b • v)).1 hp).trans ?_
  rw [eLpNorm_congr_ae (Lp.coeFn_smul a u), eLpNorm_congr_ae (Lp.coeFn_smul b v),
    eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
    Real.enorm_eq_ofReal_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu bot_le)
    (mul_le_mul_of_nonneg_left hv bot_le)).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

/-- Separation by a continuous linear functional and the Hilbert space
representation theorem transfer the closed convex bound to the weak limit. -/
theorem weak_bound {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Lp ℝ 2 μ}
    {g : Lp ℝ 2 μ} (hp : 1 ≤ p) (hb : ∀ i, eLpNorm (f i) p μ ≤ A)
    (ht : ∀ v, Tendsto (fun i => ⟪f i, v⟫) l (𝓝 ⟪g, v⟫)) :
    eLpNorm g p μ ≤ A := by
  by_contra hn
  obtain ⟨L, a, hL, ha⟩ := geometric_hahn_banach_closed_point (convex_ball μ hp A)
    (closed_ball μ p A) (show g ∉ {u : Lp ℝ 2 μ | eLpNorm u p μ ≤ A} from hn)
  have h : Tendsto (fun i => L (f i)) l (𝓝 (L g)) := by
    have he (x : Lp ℝ 2 μ) : ⟪x, (InnerProductSpace.toDual ℝ _).symm L⟫ = L x :=
      (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
    simpa only [he] using ht ((InnerProductSpace.toDual ℝ _).symm L)
  exact ha.not_ge (le_of_tendsto' h fun i => (hL _ (hb i)).le)

end SobolevTrace

end JabinWang
