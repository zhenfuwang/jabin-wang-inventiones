import JabinWang.WeakSquareBound
import JabinWang.FrobeniusSize
import JabinWang.SkewPotential
import JabinWang.TestGradient

/-!
# Attainment of the negative norm with the Frobenius convention
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d : ℕ} {ι : Type*} [Fintype ι] {P : CellAction d ι}
  {V : ι → Fin d → Cell d → ℝ} {A B : ℝ} {κ : KernelDistribution d}

/-- Periodize every entry without changing the joint Euclidean bound. -/
theorem IsPotential.frobenius_of_cell (h : IsPotential P V) (hb : 0 ≤ B)
    (hm : ∀ a j, AEMeasurable (V a j) (torusVolume d))
    (hv : ∀ᵐ x ∂torusVolume d, ∑ a, ∑ j, V a j x ^ 2 ≤ B ^ 2) :
    FrobeniusSize P B := by
  choose W hW hp he using fun a j => cell_periodic_version (hm a j)
  refine frobeniusSize_of_ae hb (V := W) ?_ hW hp ?_
  · intro a φ hφ
    rw [h a φ hφ]
    exact congrArg Neg.neg (sum_congr rfl fun j _ =>
      integral_congr_ae ((he a j).symm.mul (ae_eq_refl _)))
  · filter_upwards [hv,ae_all_iff.mpr fun a => ae_all_iff.mpr (he a)] with x hx h'
    simpa only [h'] using hx

theorem IsPotential.of_weak_limit {W : ℕ → ι → Fin d → Cell d → ℝ}
    {b : ℕ → ℝ} {U : Ultrafilter ℕ}
    (hW : ∀ n, FrobeniusPotential P (W n) (b n))
    (he : ∀ a j p, MemLp p 2 (torusVolume d) →
      Tendsto (fun n => ∫ x, W n a j x * p x ∂torusVolume d) (U : Filter ℕ)
        (𝓝 (∫ x, V a j x * p x ∂torusVolume d))) :
    IsPotential P V := by
  intro a φ hφ
  have ht' : Tendsto
      (fun n => -(∑ j, ∫ x, W n a j x * cellPartial j φ x ∂torusVolume d))
      (U : Filter ℕ) (𝓝 (-(∑ j, ∫ x, V a j x * cellPartial j φ x ∂torusVolume d))) :=
    (tendsto_finset_sum univ fun j _ => he a j _ ((hφ.partial j).memLp 2)).neg
  simp_rw [fun n => ((hW n).action a φ hφ).symm] at ht'
  exact tendsto_nhds_unique tendsto_const_nhds ht'

theorem FrobeniusSize.of_weak_limit {W : ℕ → ι → Fin d → Cell d → ℝ}
    {b : ℕ → ℝ} {U : Ultrafilter ℕ}
    (hW : ∀ n, FrobeniusPotential P (W n) (b n))
    (hB : 0 ≤ B) (ht : Tendsto b (U : Filter ℕ) (𝓝 B))
    (hv : ∀ a j, MemLp (V a j) 2 (torusVolume d))
    (he : ∀ a j p, MemLp p 2 (torusVolume d) →
      Tendsto (fun n => ∫ x, W n a j x * p x ∂torusVolume d) (U : Filter ℕ)
        (𝓝 (∫ x, V a j x * p x ∂torusVolume d))) :
    FrobeniusSize P B := by
  have ha := IsPotential.of_weak_limit hW he
  refine ha.frobenius_of_cell hB (fun a j =>
    (hv a j).1.aemeasurable) ?_
  have hw (n a j) : MemLp (W n a j) 2 (torusVolume d) := MemLp.of_bound
    ((hW n).measurable a j).aestronglyMeasurable (b n) (ae_of_all _ ((hW n).entry a j))
  have hb' (n) : ∀ᵐ x ∂(torusVolume d), ∑ p : ι × Fin d, W n p.1 p.2 x ^ 2 ≤ b n ^ 2 := by
    simp only [Fintype.sum_prod_type]
    exact ae_of_all _ (hW n).bound
  have hh := weak_square_bound (ι := ι × Fin d) (m := torusVolume d) (b := b) U (v := fun p : ι × Fin d => V p.1 p.2)
    (f := fun n p => W n p.1 p.2) (fun p => hv p.1 p.2) (fun n p => hw n p.1 p.2)
    (fun p => he p.1 p.2) hb' (ht)
  filter_upwards [hh] with x hx
  rwa [Fintype.sum_prod_type] at hx

/-- The infimum with a pointwise length bound is a minimum.
The same weak limit preserves every test in every row, and the
localized quadratic inequality preserves the joint norm. -/
theorem NegSobolev.frobenius_attained (h : NegSobolev P) :
    FrobeniusSize P (frobeniusNegativeNorm P) := by
  let μ := torusVolume d
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨b,hb,ht,hm⟩ := exists_seq_tendsto_sInf (S := {B | FrobeniusSize P B})
    h.frobenius ⟨0,fun _ hx => hx.choose_spec.nonneg⟩
  let W := fun n => (hm n).choose
  have hW (n) : FrobeniusPotential P (W n) (b n) := (hm n).choose_spec
  have hl (a : ι) (j : Fin d) := bounded_l2_cluster (m := μ) (f := fun n => W n a j) U (hW 0).nonneg
    (fun n => (hW n).measurable a j) (fun n x => ((hW n).entry a j x).trans (hb (Nat.zero_le n)))
  choose V hv he using hl
  exact FrobeniusSize.of_weak_limit (V := V) (U := U) hW
    (frobeniusNegativeNorm_nonneg _) (ht.mono_left (Ultrafilter.of_le _)) hv he
end JabinWang
