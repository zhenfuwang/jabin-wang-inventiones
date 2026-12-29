import JabinWang.JFA.WeightedStart
import JabinWang.JFA.SpecifiedLabel

/-!
# Changing only the first particle

The normalized KL cost of changing one observation is its one-site
cost divided by the particle count. The first marginal retains the
entire one-site L¹ error, independent of the particle count.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open Real
variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {p g : Z → ℝ}
    {N : ℕ} {a : (Fin N → Z) → ℝ}

def tag (g : Z → ℝ) : ∀ n : ℕ, (Fin n → Z) → ℝ
  | 0 => fun _ => 1
  | _+1 => fun z => g (z 0)

section
variable {μ : Measure Z} [IsProbabilityMeasure μ] (hg : Density μ g)
include hg

theorem tag_density (n : ℕ) : Density (iid μ n) (tag g n) := by
  cases n with
  | zero => exact unit_density _
  | succ n =>
    exact ⟨hg.measurable.comp (measurable_pi_apply 0),fun _ => hg.nonneg _,
      (integral_preserving (measurePreserving_eval (fun _ : Fin (n+1) => μ) 0)
        hg.measurable).trans hg.mass⟩

theorem tag_rows (hb : ∃ C, ∀ z, g z ≤ C) : RowFamily μ (tag g) := by
  have hbound (n) : ∃ C, ∀ z, tag g n z ≤ C := by
    obtain ⟨C,hC⟩ := hb
    cases n with
    | zero => exact ⟨1,fun _ => le_rfl⟩
    | succ n => exact ⟨C,fun _ => hC _⟩
  refine ⟨tag_density hg,hbound,?_⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hl := ENNReal.tendsto_ofReal (chance_limit.mul_const (absoluteKL μ g).toReal)
  rw [zero_mul,ENNReal.ofReal_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have he := measurePreserving_eval (fun _ : Fin (n+1) => μ) 0
  obtain ⟨hs,ht⟩ := unit_kl (Nat.succ_pos n)
    (finite_of_bound (tag_density hg (n+1)) (hbound _))
  change ENNReal.ofReal _ = particleKL μ (tag g (n+1)) (fun _ => 1)
  rw [← ENNReal.ofReal_toReal hs,ht,normalizedEntropy,
    (absoluteKL_formula hg.ae_nonneg hg.mass).2]
  have hi := integral_preserving he (hg.measurable.mul hg.measurable.log)
  change (∫ z, g (z 0) * log (g (z 0)) ∂iid μ (n+1)) = ∫ z, g z * log (g z) ∂μ at hi
  change ENNReal.ofReal _ = ENNReal.ofReal ((∫ z, g (z 0) * log (g (z 0)) ∂iid μ (n+1)) /
    ↑(n+1 : ℕ))
  rw [hi,Nat.cast_add,Nat.cast_one,chance,one_div,div_eq_inv_mul]

omit hg in
theorem tag_marginal (g : Z → ℝ) (n : ℕ) (z : Fin 1 → Z) :
    marginalDensity μ (first n) (tag g (n+1)) z = g (z 0) := by
  have he (y : {i // i ∉ Set.range (first n)} → Z) :
      tag g (n+1) ((splitParticles (first n)).symm (z,y)) = g (z 0) :=
    congrArg g (congrFun (splitParticles_symm (first n) z y) 0)
  simp [marginalDensity,he]

end

variable [SigmaFinite m]

theorem tag_error (hp : Density m p) (hp' : ∀ x, 0 < p x)
    (hg : Density (lawOfDensity m p) g) (n : ℕ) :
    eLpNorm (marginalDensity m (first n) (reweight p (tag g (n+1))) - productDensity 1 p)
      1 (iid m 1) = eLpNorm (fun z => g z - 1) 1 (lawOfDensity m p) := by
  haveI := hp.probability
  have hd := hp.tensor (n+1)
  have ha := tag_density hg (n+1)
  rw [← hp.tensor_law] at ha
  have hf := density_product hd ha
  have hd' : DominatedDensities (iid m (n+1)) (reweight p (tag g (n+1))) (productDensity (n+1) p) :=
    ⟨hf.measurable,hd.measurable,hf.ae_nonneg,hd.ae_nonneg,hf.mass,hd.mass,
      ae_of_all _ fun x hx => by simp [reweight,hx]⟩
  have he : likelihood (reweight p (tag g (n+1))) p = tag g (n+1) := by
    funext z
    have hb : 0 < productDensity (n+1) p z := Finset.prod_pos fun _ _ => hp' _
    exact mul_div_cancel_left₀ _ hb.ne'
  rw [marginal_l1_likelihood hp hd' (first n),he]
  refine Eq.trans ?_ (eLpNorm_comp_measurePreserving (hg.measurable.sub measurable_const).aestronglyMeasurable
    (measurePreserving_eval (fun _ : Fin 1 => lawOfDensity m p) 0))
  congr 1
  funext z
  simp [tag_marginal,productDensity]

end
end JabinWang.JFA.Examples
