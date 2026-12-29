import JabinWang.JFA.Cancellation

/-!
# Lemmas 1 and 2 of Jabin and Wang (2016)

The N² summands are pairwise orthogonal, including pairs with coincident
indices. The first moment only needs an integrable score and the second
only needs finite velocity Fisher information.
-/

namespace JabinWang.JFA

open MeasureTheory Finset

noncomputable section

variable {Z X V : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {μ : Measure Z} {π : Z → X} {K : X → X → V} {S : Z → V} {M : ℝ} {N : ℕ}

/-- A single ordered pair in (1.13). -/
def term (μ : Measure Z) (π : Z → X) (K : X → X → V) (S : Z → V)
    (a : Fin N × Fin N) (z : Fin N → Z) := fluctuation μ π K S (z a.1) (z a.2)

omit [MeasurableSpace X] in
theorem remainder_sum (z : Fin N → Z) :
    remainder μ π K S z = (∑ a, term μ π K S a z) / N := by
  rw [Fintype.sum_prod_type]
  rfl

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [IsProbabilityMeasure μ] (hK : BoundedForce K M) (hs : VelocityScore μ π S)

include hK hs

theorem term_measurable (a : Fin N × Fin N) : Measurable (term μ π K S a) :=
  (fluctuation_measurable hK hs).comp
    (show Measurable (fun z : Fin N → Z => (z a.1,z a.2)) from
      (measurable_pi_apply a.1).prodMk (measurable_pi_apply a.2))

theorem term_integrable (a : Fin N × Fin N) :
    Integrable (term μ π K S a) (iid μ N) := by
  have he := measurePreserving_eval (fun _ : Fin N => μ) a.1
  have hi := (he.integrable_comp hs.integrable.norm.aestronglyMeasurable).mpr hs.integrable.norm
  exact (hi.const_mul (2*M)).mono' (term_measurable hK hs a).aestronglyMeasurable
    (ae_of_all _ fun z => hK.fluctuation_le π S (z a.1) (z a.2))

theorem term_mean_zero (a : Fin N × Fin N) : (∫ z, term μ π K S a z ∂iid μ N) = 0 := by
  let I : MultiIndex N 1 := fun _ => a.1
  let J : MultiIndex N 1 := fun _ => a.2
  have h : pairProduct (fluctuation μ π K S) I J = term μ π K S a := by
    funext z
    simp [pairProduct,I,J,term]
  rw [← h]
  exact singleton_score hK hs (h.symm ▸ term_integrable hK hs a)
    (b := a.1) (by simp [multiplicity,I])

theorem lemma1 (N : ℕ) :
    Integrable (remainder μ π K S) (iid μ N) ∧
      (∫ z, remainder μ π K S z ∂iid μ N) = 0 := by
  have hi := term_integrable (N := N) hK hs
  refine ⟨?_,?_⟩
  · rw [show remainder μ π K S (N := N) = _ from funext remainder_sum]
    exact (integrable_finset_sum _ fun a _ => hi a).div_const _
  · simp_rw [remainder_sum]
    rw [integral_div, integral_finset_sum _ (fun a _ => hi a)]
    simp [term_mean_zero hK hs]

variable (hF : Integrable (fun z => ‖S z‖ ^ 2) μ)

include hF

theorem term_square (a : Fin N × Fin N) :
    Integrable (fun z => term μ π K S a z ^ 2) (iid μ N) ∧
    (∫ z, term μ π K S a z ^ 2 ∂iid μ N) ≤ 4 * M ^ 2 * ∫ z, ‖S z‖ ^ 2 ∂μ := by
  have he := measurePreserving_eval (fun _ : Fin N => μ) a.1
  have hi : Integrable (fun z => 4 * M ^ 2 * ‖S (z a.1)‖ ^ 2) (iid μ N) :=
    ((he.integrable_comp hF.aestronglyMeasurable).mpr hF).const_mul _
  have hle (z : Fin N → Z) : term μ π K S a z ^ 2 ≤ 4 * M ^ 2 * ‖S (z a.1)‖ ^ 2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hK.fluctuation_le π S (z a.1) (z a.2)) 2).trans_eq
      (by ring)
  have hi' : Integrable (fun z => term μ π K S a z ^ 2) (iid μ N) :=
    hi.mono' ((term_measurable hK hs a).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle z)
  refine ⟨hi',(integral_mono hi' hi hle).trans_eq ?_⟩
  rw [integral_const_mul]
  congr 1
  exact (integral_map he.measurable.aemeasurable
    (f := fun z => ‖S z‖ ^ 2) (by rw [he.map_eq]; exact hF.aestronglyMeasurable)).symm.trans
      (by rw [he.map_eq])

theorem term_product_integrable (a b : Fin N × Fin N) :
    Integrable (fun z => term μ π K S a z * term μ π K S b z) (iid μ N) := by
  refine ((term_square hK hs hF a).1.add (term_square hK hs hF b).1).mono'
    ((term_measurable hK hs a).mul (term_measurable hK hs b)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_nonneg (|term μ π K S a z| - |term μ π K S b z|),
    sq_abs (term μ π K S a z),sq_abs (term μ π K S b z)]

variable [CompleteSpace V]

omit hK hs hF in
private theorem distinct_pairs {i j k l : Fin N} (hne : (i,j) ≠ (k,l)) :
    (∃ b, multiplicity ![i,k] b = 1) ∨
      ∃ b, multiplicity ![i,k] b = 0 ∧ multiplicity ![j,l] b = 1 := by
  have hu : (univ : Finset (Fin 2)) = {0,1} := by decide
  by_cases hik : i = k
  · subst k
    have hjl : j ≠ l := fun e => hne (by rw [e])
    by_cases hij : i = j
    · subst j
      exact Or.inr ⟨l, by simp [multiplicity,hu,filter_insert,filter_singleton,hjl]⟩
    · exact Or.inr ⟨j, by simp [multiplicity,hu,filter_insert,hij,hjl.symm]⟩
  · exact Or.inl ⟨i, by simp [multiplicity,hu,filter_insert,Ne.symm hik]⟩

/-- The diagonal is included in the orthogonality identity. -/
theorem orthogonal_terms {a b : Fin N × Fin N} (hne : a ≠ b) :
    (∫ z, term μ π K S a z * term μ π K S b z ∂iid μ N) = 0 := by
  have h : pairProduct (fluctuation μ π K S) ![a.1,b.1] ![a.2,b.2] =
      fun z => term μ π K S a z * term μ π K S b z := by
    funext z
    simp [pairProduct, Fin.prod_univ_two, term]
  have hi := term_product_integrable hK hs hF a b
  rw [← h] at hi
  exact (congrArg (fun f => ∫ z, f z ∂iid μ N) h.symm).trans
    (lemma3 hK hs hi (distinct_pairs hne))

/-- The exact diagonal reduction preceding the bound in Lemma 2. -/
theorem variance_identity (N : ℕ) :
    (∫ z, |remainder μ π K S z| ^ 2 ∂iid μ N) =
      (∑ a : Fin N × Fin N, ∫ z, term μ π K S a z ^ 2 ∂iid μ N) / (N : ℝ)^2 := by
  have hi := term_product_integrable (N := N) hK hs hF
  simp only [sq_abs, remainder_sum, div_pow, integral_div]
  congr 1
  simp only [sq, sum_mul_sum]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => hi a b))]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finset_sum _ (fun b _ => hi a b)]
  exact sum_eq_single_of_mem a (mem_univ _) fun b _ hb => orthogonal_terms hK hs hF hb.symm

theorem lemma2 (hn : 0 < N) :
    (∫ z, |remainder μ π K S z| ^ 2 ∂iid μ N) ≤ 4 * M ^ 2 * ∫ z, ‖S z‖ ^ 2 ∂μ := by
  rw [variance_identity hK hs hF]
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum (fun a _ => (term_square hK hs hF a).2)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

end
end JabinWang.JFA
