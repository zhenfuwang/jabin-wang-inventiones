import JabinWang.JFA.Mixture

/-!
# A distinguished label can keep a fixed bias

This is a probability example about the marginal deduction in Theorem 2.
One prescribed particle has law δ_true. All other particles are fair.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section

def coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure coin where
  measure_univ := by
    simp [coin,← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem coin_average (f : Bool → ℝ) : (∫ x, f x ∂coin) = (f false + f true) / 2 := by
  rw [coin,integral_smul_measure,integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)),integral_dirac,integral_dirac]
  simp [div_eq_inv_mul]

def heads (x : Bool) : ℝ := if x then 2 else 0

theorem heads_density : Density coin heads := by
  refine ⟨measurable_of_finite _,fun x => ?_,?_⟩
  · cases x <;> norm_num [heads]
  · rw [coin_average]
    norm_num [heads]

theorem heads_entropy : FiniteEntropyDensity coin heads :=
  ⟨heads_density.ae_nonneg,heads_density.mass,Integrable.of_finite⟩

def first (n : ℕ) : Fin 1 ↪ Fin (n+1) := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩

def biased (n : ℕ) (z : Fin (n+1) → Bool) := heads (z 0)

theorem biased_density (n : ℕ) : Density (iid coin (n+1)) (biased n) :=
  ⟨heads_density.measurable.comp (measurable_pi_apply 0),fun z => heads_density.nonneg (z 0),
    (integral_preserving (measurePreserving_eval (fun _ : Fin (n+1) => coin) 0)
      heads_density.measurable).trans heads_density.mass⟩

theorem biased_entropy :
    Tendsto (fun n => particleKL coin (biased n) (fun _ => 1)) atTop (𝓝 0) := by
  have hl := ENNReal.tendsto_ofReal (chance_limit.mul_const (absoluteKL coin heads).toReal)
  rw [zero_mul, ENNReal.ofReal_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have he := measurePreserving_eval (fun _ : Fin (n+1) => coin) 0
  have hf : FiniteEntropyDensity (iid coin (n+1)) (biased n) :=
    ⟨(biased_density n).ae_nonneg,(biased_density n).mass,
      he.integrable_comp_of_integrable heads_entropy.finite⟩
  obtain ⟨hs,ht⟩ := unit_kl (Nat.succ_pos n) hf
  dsimp only
  rw [← ENNReal.ofReal_toReal hs, ht, normalizedEntropy,
    (absoluteKL_formula heads_density.ae_nonneg heads_density.mass).2]
  have hi := integral_preserving he (heads_density.measurable.mul heads_density.measurable.log)
  change ENNReal.ofReal _ = ENNReal.ofReal ((∫ z, heads (z 0) * log (heads (z 0))
    ∂iid coin (n+1)) / ↑(n+1 : ℕ))
  change (∫ z, heads (z 0) * log (heads (z 0)) ∂iid coin (n+1)) = ∫ b, heads b * log (heads b) ∂coin at hi
  congr 1
  rw [hi, Nat.cast_add,Nat.cast_one,chance,one_div,div_eq_inv_mul]

theorem first_marginal (n : ℕ) (z : Fin 1 → Bool) :
    marginalDensity coin (first n) (biased n) z = heads (z 0) := by
  have he (y : {i // i ∉ Set.range (first n)} → Bool) :
      biased n ((splitParticles (first n)).symm (z,y)) = heads (z 0) :=
    congrArg heads (congrFun (splitParticles_symm (first n) z y) 0)
  simp [marginalDensity,he]

/-- Per-particle KL tends to zero but the first marginal stays at
L¹ distance one from the reference. -/
theorem specified_label :
    (∀ n, Density (iid coin (n+1)) (biased n)) ∧
    Tendsto (fun n => particleKL coin (biased n) (fun _ => 1)) atTop (𝓝 0) ∧
    ∀ n, eLpNorm (marginalDensity coin (first n) (biased n) -
      productDensity 1 (fun _ => 1)) 1 (iid coin 1) = 1 := by
  refine ⟨biased_density,biased_entropy,fun n => ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm]
  have he (z : Fin 1 → Bool) : ‖(marginalDensity coin (first n) (biased n) -
      productDensity 1 (fun _ => 1) : (Fin 1 → Bool) → ℝ) z‖ₑ = 1 := by
    simp only [Pi.sub_apply,first_marginal,productDensity,Finset.prod_const_one]
    cases h : z 0 <;> norm_num [heads]
  simp only [he]
  simp

end
end JabinWang.JFA.Examples
