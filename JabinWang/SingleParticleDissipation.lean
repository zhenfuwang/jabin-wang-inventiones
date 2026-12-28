import JabinWang.SingleParticleGradient

/-!
# The one-particle entropy inequality on the torus
-/

namespace JabinWang

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace SingleParticle

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {f g : Cell d → ℝ}
  {ρ : ℝ → (Fin 1 → Cell d) → ℝ} {φ : ℝ × Cell d → ℝ}
  {σ T s : ℝ} {w : Fin 1 → ℝ × (Fin 1 → Cell d) → E}

theorem kernel_term (μ : Measure (ℝ × (Fin 1 → Cell d))) (κ : KernelDistribution d) :
    kernelParticleDivergence μ κ = 0 := by
  have h : limUnder atTop (fun _ : ℕ => (0 : ℝ)) = 0 := tendsto_const_nhds.limUnder_eq
  simp [kernelParticleDivergence, particleAction, pairRow, h]

theorem force_term (hm : Measurable (Function.uncurry ρ)) (hn : ∀ s x, 0 ≤ ρ s x)
    (s : ℝ) (f : Cell d → ℝ) :
    (∫ z, liftSum 1 (fun _ => f) z ∂particleLaw (jointVolume 1 d) ρ s) =
      ∫ z, density ρ z.1 z.2 * f z.2 ∂slab d s := by
  have hw : Measurable (fun z : ℝ × (Fin 1 → Cell d) => ENNReal.ofReal (ρ z.1 z.2)) :=
    hm.ennreal_ofReal
  rw [particleLaw, integral_withDensity_eq_integral_toReal_smul hw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [liftSum, Fin.sum_univ_one, ENNReal.toReal_ofReal (hn _ _), smul_eq_mul]
  exact ((slab_preserving d s).integral_comp' (fun z => ρ z.1 z.2 * f (z.2 0))).symm

theorem force_integrable (hm : Measurable (Function.uncurry ρ)) (hn : ∀ s x, 0 ≤ ρ s x)
    (hp : ∀ t ∈ Icc 0 s, (∫ x, ρ t x ∂jointVolume 1 d) = 1)
    (hF : BoundedDivergence F f e) :
    Integrable (fun z => density ρ z.1 z.2 * f z.2) (slab d s) := by
  have hi : Integrable (Function.uncurry (density ρ)) (slab d s) :=
    (slab_preserving d s).integrable_comp_of_integrable (integrable_configuration_density hm hn hp)
  have hb : ∀ᵐ x ∂torusVolume d, ‖f x‖ ≤ divergenceSize f :=
    ae_restrict_of_ae hF.distributional.div_bound
  have ht : MemLp (fun z : ℝ × Cell d => f z.2) ∞ (slab d s) :=
    memLp_top_of_bound (hF.div_measurable.comp measurable_snd).aestronglyMeasurable
      _ (Measure.quasiMeasurePreserving_snd.ae hb)
  exact hi.mul_of_top_left ht

theorem entropy (h : DissipationAt ρ w e f κ σ s) :
    Integrable (fun x => density ρ s x * Real.log (density ρ s x)) (torusVolume d) := by
  have hu := (embed_preserving d).integrable_comp_of_integrable
    (g := fun y => ρ s y * Real.log (ρ s y)) h.entropy
  simpa only [Function.comp_def, density] using hu

omit [InnerProductSpace ℝ E] in
theorem dissipation (hm : Measurable (Function.uncurry ρ)) (hn : ∀ s x, 0 ≤ ρ s x)
    (h : KernelDissipation ρ w f κ σ s) :
    (∫ x, density ρ s x * Real.log (density ρ s x) ∂torusVolume d) +
        σ * (∫ z, ‖gradient w z‖ ^ 2 / density ρ z.1 z.2 ∂slab d s) ≤
      (∫ x, density ρ 0 x * Real.log (density ρ 0 x) ∂torusVolume d) -
        ∫ z, density ρ z.1 z.2 * f z.2 ∂slab d s := by
  unfold KernelDissipation at h
  dsimp only at h
  rw [kernel_term,sub_zero,force_term hm hn, fisher_eq] at h
  unfold logPairing at h
  rw [integral,integral] at h
  exact h

end SingleParticle

end JabinWang
