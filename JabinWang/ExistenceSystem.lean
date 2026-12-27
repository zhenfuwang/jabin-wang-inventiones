import JabinWang.ExistenceConfiguration
import JabinWang.ExistenceProduction
import JabinWang.DivergenceSize
import JabinWang.KernelDecomposition
import JabinWang.ParticleRows

/-!
# Coefficients of the particle equation in weak form
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lift_top {u : Cell d → ℝ} (hu : MemLp u ∞ (torusVolume d)) (i : Fin N) :
    MemLp (fun z => u (z.2 i)) ∞ (region N d T) := by
  have hi := hu.comp_measurePreserving (measurePreserving_eval
    (fun _ : Fin N => torusVolume d) i)
  obtain ⟨v,he,hm,C,hC⟩ := bounded_version hi
  have hv : MemLp (fun z => v z.2) ∞ (region N d T) :=
    memLp_top_of_bound (hm.comp measurable_snd).aestronglyMeasurable C
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hC z.2))
  exact hv.ae_eq (Measure.quasiMeasurePreserving_snd.ae he.symm)

structure System (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  σ : ℝ
  positive : 0 < σ
  e : Fin d → E
  orthonormal : Orthonormal ℝ e
  F : Cell d → E
  f : Cell d → ℝ
  bounded : MemLp F ∞ (torusVolume d)
  divergence : BoundedDivergence F f e
  κ : KernelDistribution d
  W : Fin d → Fin d → Cell d → ℝ
  U : Fin d → Cell d → ℝ
  B : ℝ
  split : KernelSplit κ W U B

namespace System
variable (L : System d E)

noncomputable def outside (i : Fin N) (a : Fin d) (z : SpaceTime N d) :=
  ⟪L.F (z.2 i), L.e a⟫

theorem force_top (a : Fin d) : MemLp (fun x => ⟪L.F x, L.e a⟫) ∞ (torusVolume d) :=
  L.bounded.inner_const (𝕜 := ℝ) (L.e a)

theorem outside_top (i : Fin N) (a : Fin d) (T : ℝ) :
    MemLp (L.outside i a) ∞ (region N d T) := lift_top (L.force_top a) i

theorem vector_top (i : Fin N) (a : Fin d) (T : ℝ) :
    MemLp (particleRow (L.U a) i) ∞ (region N d T) :=
  particleRow_memLp (L.split.vector_meas a) (L.split.vector_bound a) i

theorem matrix_top (i : Fin N) (a j : Fin d) (T : ℝ) :
    MemLp (particleRow (L.W a j) i) ∞ (region N d T) :=
  particleRow_memLp (L.split.matrix_meas a j) (L.split.matrix_bound a j) i

noncomputable def production (N : ℕ) (T : ℝ) : Production (region N d T) (Axis N d) where
  σ := L.σ
  positive := L.positive
  f := liftSum N (fun _ => L.f)
  U k := particleRow (L.U k.2) k.1
  divergence := memLp_finset_sum _ fun i _ => lift_top L.divergence.div_mem i
  potential k := L.vector_top k.1 k.2 T

end System

end JabinWang.Existence
