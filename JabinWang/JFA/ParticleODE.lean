import JabinWang.JFA.LipschitzTrace
import JabinWang.JFA.KineticPDE
import JabinWang.Empirical

/-!
# Deterministic particle trajectories and the empirical Vlasov equation

The particles solve the off-diagonal system almost everywhere in time.
The equation for their empirical measure uses the actual values of
the force at particle locations, including collisions.
-/

namespace JabinWang.JFA

open MeasureTheory Set Filter
open scoped NNReal Topology ContDiff
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T t : ℝ} {N : ℕ} {z : ℝ → Fin N → Phase V} {K : V → V → V}

/-- Finite-time trajectories of the deterministic system. No uniqueness
or pointwise differentiability at exceptional times is required. -/
structure ParticleODE (K : V → V → V) (z : ℝ → Fin N → Phase V) (T : ℝ) : Prop where
  lip : ∀ i, ∃ L, LipschitzOnWith L (fun s => z s i) (Icc 0 T)
  derivative : ∀ i, ∀ᵐ s ∂volume.restrict (Icc 0 T),
    HasDerivAt (fun r => z r i) ((z s i).2,particleDrift Prod.fst K N s (z s) i) s

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem empirical_field (h0 : ∀ x, K x x = 0) (s : ℝ) (x : Fin N → Phase V) (i : Fin N) :
    field (empiricalLaw x) Prod.fst K (x i).1 = particleDrift Prod.fst K N s x i := by
  have he := Finset.add_sum_erase Finset.univ (fun j => K (x i).1 (x j).1) (Finset.mem_univ i)
  simp only [h0,zero_add] at he
  rw [field,empiricalLaw,integral_smul_measure,integral_finset_sum_measure
    (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,← he,particleDrift]

def vlasovTest (μ : ℝ → Measure (Phase V)) (K : V → V → V) (ψ : Point V → ℝ)
    (s : ℝ) (x : Phase V) :=
  fderiv ℝ ψ (s,x) (1,x.2,field (μ s) Prod.fst K x.1)

/-- The zero-diffusion equation on a probability curve, including both
endpoint pairings. The probability measures need not have densities. -/
def MeasureVlasov (μ : ℝ → Measure (Phase V)) (K : V → V → V) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, IsProbabilityMeasure (μ t)) ∧
  ∀ ψ : Point V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    PathIntegrable μ (vlasovTest μ K ψ) T ∧ ∀ t ∈ Icc 0 T,
      (∫ x, ψ (t,x) ∂μ t) - (∫ x, ψ (0,x) ∂μ 0) = accumulated μ (vlasovTest μ K ψ) t

theorem ParticleODE.site (h : ParticleODE K z T) (h0 : ∀ x, K x x = 0)
    {ψ : Point V → ℝ} (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : t ∈ Icc 0 T) (i : Fin N) :
    let g := fun s => vlasovTest (fun r => empiricalLaw (z r)) K ψ s (z s i)
    IntegrableOn g (Icc 0 t) ∧ (∫ s in Icc 0 t, g s) = ψ (t,z t i) - ψ (0,z 0 i) := by
  obtain ⟨L,hl⟩ := h.lip i
  obtain ⟨M,hm⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  have hu := hm.comp_lipschitzOnWith
    (LipschitzWith.id.lipschitzOnWith.prodMk (hl.mono (Icc_subset_Icc_right ht.2)))
  refine lipschitz_on_trace hu ht.1 ?_
  filter_upwards [restrict_time (h.derivative i) ht] with s hs
  rw [vlasovTest,empirical_field h0 s]
  exact (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk hs)

/-- Integrating a function under a finite empirical measure needs no
global measurability assumption. -/
theorem empirical_test (x : Fin N → Phase V) (g : Phase V → ℝ) :
    (∫ y, g y ∂empiricalLaw x) = (∑ i, g (x i)) / N := by
  rw [empiricalLaw,integral_smul_measure,integral_finset_sum_measure
    (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,div_eq_inv_mul]

/-- Equation (1.9) solves the deterministic Vlasov equation whenever
the indicated trajectories solve the particle system. -/
theorem ParticleODE.empirical (h : ParticleODE K z T) (h0 : ∀ x, K x x = 0)
    (hn : 0 < N) (hT : 0 ≤ T) :
    MeasureVlasov (fun s => empiricalLaw (z s)) K T := by
  refine ⟨fun _ _ => empirical_probability hn _,?_⟩
  intro ψ hd hc
  let g := vlasovTest (fun s => empiricalLaw (z s)) K ψ
  have hi (t) (ht : t ∈ Icc 0 T) (i) :
      IntegrableOn (fun s => g s (z s i)) (Icc 0 t) :=
    (h.site h0 hd hc ht i).1
  refine ⟨⟨ae_of_all _ fun s => ?_,?_⟩,?_⟩
  · exact (integrable_finset_sum_measure.mpr
      (fun _ _ => integrable_dirac (by simp))).smul_measure
        (ENNReal.inv_ne_top.mpr (Nat.cast_pos.mpr hn).ne')
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    simp_rw [empirical_test]
    exact (integrable_finset_sum _ (fun i _ => hi T (right_mem_Icc.mpr hT) i)).div_const _
  · intro t ht
    rw [accumulated,intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
    simp_rw [empirical_test]
    rw [integral_div,integral_finset_sum _ (fun i _ => hi t ht i),← sub_div,
      ← Finset.sum_sub_distrib]
    exact congrArg (· / (N:ℝ)) (Finset.sum_congr rfl fun i _ => (h.site h0 hd hc ht i).2.symm)

end
end JabinWang.JFA
