import JabinWang.ShearInitialCost
import JabinWang.RandomLabel

/-!
# Transfer of cost failure to exchangeable particle densities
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

variable {a b : ℝ}

def labelDensity (N : ℕ) (u : Cell m → ℝ) : State N m → ℝ :=
  randomLabel N (fun x => u (transverse x))

theorem label_lower (hN : 0 < N) (hl : ∀ y, a ≤ u y) (x : State N m) :
    a ≤ labelDensity N u x := by
  rw [labelDensity,randomLabel,le_div_iff₀ (Nat.cast_pos.mpr hN)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm a]
    using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hl (transverse (x i)))

theorem transverse_entropy (hu : Measurable u) (hn : ∀ y, 0 ≤ u y)
    (hf : FiniteEntropyDensity (torusVolume m) u) :
    let v := fun x => u (transverse x)
    FiniteEntropyDensity (torusVolume (m+1)) v ∧
      absoluteKL (torusVolume (m+1)) v = absoluteKL (torusVolume m) u := by
  intro v
  have he := transverse_preserving m
  have hv : FiniteEntropyDensity (torusVolume (m+1)) v := by
    refine ⟨ae_of_all _ fun x => hn (transverse x),(integral_preserving he hu).trans hf.mass,?_⟩
    simpa only [Function.comp_apply,v] using he.integrable_comp_of_integrable hf.finite
  have ha := absoluteKL_formula hv.nonneg hv.mass
  have hb := absoluteKL_formula hf.nonneg hf.mass
  refine ⟨hv,?_⟩
  have hx : (absoluteKL (torusVolume (m+1)) v).toReal =
      (absoluteKL (torusVolume m) u).toReal :=
    ha.2.trans ((integral_preserving he (hu.mul hu.log)).trans hb.2.symm)
  exact (ENNReal.ofReal_toReal (ha.1.mpr hv.finite)).symm.trans
    ((congrArg ENNReal.ofReal hx).trans (ENNReal.ofReal_toReal (hb.1.mpr hf.finite)))

theorem label_cost (hi : Integrable g (torusVolume m)) (hu : Measurable u)
    (hn : ∀ y, 0 ≤ u y) (i : Fin N)
    (h : Integrable (fun x => labelDensity N u x * cost g (observe i x)) (base N m)) :
    Integrable (fun y => u y * cost g y) (torusVolume m) := by
  apply ((observe_preserving m i).integrable_comp
    (hu.mul (cost_measurable hi)).aestronglyMeasurable).mp
  have hm := (hu.mul (cost_measurable hi)).comp (observe i).continuous.measurable
  refine (h.const_mul (N:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖u (observe i x) * cost g (observe i x)‖ ≤
    N * (labelDensity N u x * cost g (observe i x))
  rw [Real.norm_of_nonneg (mul_nonneg (hn _) (cost_nonneg _ _)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_randomLabel (u := fun x => u (transverse x))
    (fun x => hn _) x i) (cost_nonneg _ _)

end Shear

end

end JabinWang
