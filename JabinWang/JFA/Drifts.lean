import JabinWang.JFA.RegularizedTests

/-!
# Initial entropy and the two kinetic drifts
-/

namespace JabinWang.JFA

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z}

theorem Density.positive_ae {p : Z → ℝ} (h : Density m p) :
    ∀ᵐ z ∂lawOfDensity m p, 0 < p z := by
  apply (ae_withDensity_iff h.measurable.ennreal_ofReal).mpr
  exact ae_of_all _ fun z hz => lt_of_not_ge fun hn => hz (ENNReal.ofReal_eq_zero.mpr hn)

theorem dominated_of_finite {p q : Z → ℝ} (hp : Density m p) (hq : Density m q)
    (hd : densityKL m p q ≠ ∞) : DominatedDensities m p q := by
  have hac : lawOfDensity m p ≪ lawOfDensity m q := (klDiv_ne_top_iff.mp hd).1
  have hx := hq.positive_ae.filter_mono hac.ae_le
  refine ⟨hp.measurable,hq.measurable,hp.ae_nonneg,hq.ae_nonneg,hp.mass,hq.mass,?_⟩
  filter_upwards [(ae_withDensity_iff hp.measurable.ennreal_ofReal).mp hx] with z hz hq0
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (by_contra fun hn =>
    (hz hn).ne' hq0)) (hp.nonneg _)

/-- The initial cross entropy follows from finite KL and finite absolute
entropy. The initial density need not have a positive lower bound. -/
theorem logPair_of_finite {p q : Z → ℝ} (hp : Density m p) (hq : Density m q)
    (hi : Integrable (fun y => Real.log (p y)) (lawOfDensity m p))
    (hd : densityKL m p q ≠ ∞) : LogPair m p q := by
  have h := dominated_of_finite hp hq hd
  have hac : lawOfDensity m p ≪ lawOfDensity m q := (klDiv_ne_top_iff.mp hd).1
  have hx := hq.positive_ae.filter_mono hac.ae_le
  have hg := (hp.weighted (fun y => Real.log (p y / q y))).mpr (h.formula.1.mp hd)
  refine ⟨hp,hq,h.support,hi,(hi.sub hg).congr ?_⟩
  filter_upwards [hp.positive_ae,hx] with z hpz hqz
  rw [Pi.sub_apply,Real.log_div hpz.ne' hqz.ne',sub_sub_cancel]

theorem finite_of_particleKL {N : ℕ} {p : (Fin N → Z) → ℝ} {q : Z → ℝ}
    (hd : particleKL m p q ≠ ∞) : densityKL (iid m N) p (productDensity N q) ≠ ∞ :=
  fun he => hd (ENNReal.div_eq_top.mpr (Or.inr ⟨he,ENNReal.natCast_ne_top N⟩))

variable {ι Y X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {π : Z → X} {K : X → X → V} {M : ℝ} {N : ℕ}

/-- The force acting on one site in the Vlasov equation. -/
def meanDrift (m : Measure Z) (π : Z → X) (K : X → X → V)
    (q : ℝ → Z → ℝ) (s : ℝ) (z : Z) :=
  field (laws m q s) π K (π z)

/-- The actual off-diagonal force in the Liouville equation. -/
def particleDrift (π : Z → X) (K : X → X → V) (N : ℕ)
    (_ : ℝ) (z : Fin N → Z) (i : Fin N) : V :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, K (π (z i)) (π (z j))

def driftGap (x : Y → ι → Z) (b : ℝ → Y → ι → V) (a : ℝ → Z → V)
    (s : ℝ) (y : Y) (i : ι) := b s y i - a s (x y i)

omit [MeasurableSpace X] in
theorem particle_work_eq {p : ℝ → (Fin N → Z) → ℝ} {q : ℝ → Z → ℝ} {S : ℝ → Z → V}
    (hn : 0 < N) (h0 : ∀ x, K x x = 0) :
    testWork (iid m N) (fun z i => z i) p
      (driftGap (fun z i => z i) (particleDrift π K N) (meanDrift m π K q)) S =
    particleWork m π K p q S := by
  funext s
  exact integral_congr_ae (ae_of_all _ fun z => (remainder_eq hn h0 z).symm)

omit [MeasurableSpace X] in
theorem mean_work_eq {p q : ℝ → Z → ℝ} {S : ℝ → Z → V} :
    testWork m oneSite p (driftGap oneSite (singleScore (meanDrift m π K p))
      (meanDrift m π K q)) S = vlasovWork m π K p q S := by
  funext s
  simp [testWork,work,driftGap,oneSite,singleScore,meanDrift,vlasovWork]

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

omit [BorelSpace V] [SecondCountableTopology V] [MeasurableSpace Z] in
theorem BoundedForce.particleDrift_le (h : BoundedForce K M) (π : Z → X)
    (hn : 0 < N) (s : ℝ) (z : Fin N → Z) (i : Fin N) :
    ‖particleDrift π K N s z i‖ ≤ M := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  rw [particleDrift,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hN).le,inv_mul_le_iff₀ hN]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun j _ => h.bound (π (z i)) (π (z j)))).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))) h.nonneg

theorem BoundedForce.particleDrift_measurable (h : BoundedForce K M) (hπ : Measurable π)
    (s : ℝ) (i : Fin N) : Measurable fun z => particleDrift π K N s z i := by
  unfold particleDrift
  refine measurable_const.smul (Finset.measurable_sum _ fun j _ => ?_)
  exact h.measurable.comp ((hπ.comp (measurable_pi_apply i)).prodMk
    (hπ.comp (measurable_pi_apply j)))

theorem BoundedForce.meanDrift_bound (h : BoundedForce K M) (hπ : Measurable π)
    {q : ℝ → Z → ℝ} {s : ℝ} (hq : Density m (q s)) :
    (∀ z, ‖meanDrift m π K q s z‖ ≤ M) ∧ Measurable (meanDrift m π K q s) := by
  haveI : IsProbabilityMeasure (laws m q s) := hq.probability
  exact ⟨fun z => h.field_le π _, (h.field_measurable hπ).comp hπ⟩

end
end JabinWang.JFA
