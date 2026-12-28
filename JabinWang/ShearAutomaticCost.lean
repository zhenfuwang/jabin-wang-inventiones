import JabinWang.ShearNearUniform

/-!
# Automatic exponential moments in low dimensions and under a form bound
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

open EntropyTests

variable {a b : ℝ}

theorem cost_bounded_low (hm : m < 2) (hi : Integrable g (torusVolume m)) :
    ∃ C : ℝ, ∀ y, cost g y ≤ C := by
  let s := poleOrder m
  have hs : s < 0 := by
    have h : (m:ℝ) < 2 := by exact_mod_cast hm
    unfold s poleOrder
    linarith
  let B := -(Green.ceiling m ^ (-s)) / s
  have hB : 0 ≤ B := div_nonneg_of_nonpos
    (neg_nonpos.mpr (Real.rpow_nonneg (ceiling_pos m).le _)) hs.le
  let ν := lawOfDensity (torusVolume m) (fun y => ‖g y‖)
  haveI : IsFiniteMeasure ν := speed_finite hi
  refine ⟨∫ _ : Cell m, B ∂ν,fun y => ?_⟩
  apply ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ => hB)
  apply iSup_le
  intro n
  exact ENNReal.ofReal_le_ofReal (integral_mono (test_integrable ν (pair_test n y))
    (integrable_const B) (fun x => by
      rw [pair,potential_eq hs.ne]
      exact div_le_div_of_nonpos_of_le hs.le
        (by linarith only [barrier_pos (scale_mem n).1 s (x + (-offset m - y))])))

theorem exponential_low (hm : m ≤ 2) (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    ExponentialCost g := by
  rcases hm.eq_or_lt with rfl | hm'
  · apply (exponential_iff_all (by decide) (by decide : 0 < 1) hi).mpr
    intro p hp
    exact (admissible_cost_iff (by decide) hp hg hi).mp (admissible_planar one_pos hp hg hi)
  obtain ⟨C,hC⟩ := cost_bounded_low hm' hi
  refine ⟨1,one_pos,Integrable.of_bound (measurable_const.mul
    (cost_measurable hi)).exp.aestronglyMeasurable (exp C) (ae_of_all _ fun y => ?_)⟩
  rw [Real.norm_of_nonneg (exp_pos _).le,one_mul]
  exact exp_le_exp.mpr (hC y)

theorem exponential_form (hg : Speed g) (hb : FormMultiplier g) : ExponentialCost g := by
  rcases le_or_gt m 2 with hm|hm
  · exact exponential_low hm hg.measurable hg.integrable
  have hh : 1 < m := by omega
  apply (exponential_iff_all hh (by decide : 0 < 1) hg.integrable).mpr
  intro p hp
  exact (admissible_cost_iff hh hp hg.measurable hg.integrable).mp (admissible_form one_pos hp hg hb)

theorem exponential_weak {q : ℝ} (hg : Speed g) (hq : (m:ℝ)/2 ≤ q)
    (ht : WeakTail (torusVolume m) q g B) : ExponentialCost g := by
  rcases le_or_gt m 2 with hm|hm
  · exact exponential_low hm hg.measurable hg.integrable
  exact exponential_form hg ((ht.lower (by positivity) hq).formMultiplier hm)

end Shear

end

end JabinWang
