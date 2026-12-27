import JabinWang.RepulsivePotential

/-!
# An exponential time test for an eigenfunction of the particle Laplacian
-/

namespace JabinWang

open MeasureTheory Set InteractionFields
open scoped RealInnerProductSpace ENNReal ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B T s σ : ℝ} {U : (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

variable {r a L V : ℝ} {p : (Fin N → Cell d) → ℝ}

namespace RepulsivePotential

open Real

variable (h : RepulsivePotential κ K U B r a L V)
  (he : Orthonormal ℝ e) (hσ : 0 < σ)
  (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 κ σ σ T)

noncomputable def speed (ρ : ℝ → (Fin N → Cell d) → ℝ) (U : (Fin N → Cell d) → ℝ)
    (σ r b t : ℝ) :=
  exp (b*t) * ((b - σ*r) * mean (ρ t) U + mean (ρ t) (forceSquare U))

include h he hp in
theorem balance (hs : s ∈ Icc 0 T) (b : ℝ) :
    IntervalIntegrable (speed ρ U σ r b) volume 0 s ∧
    (∫ t in (0 : ℝ)..s, speed ρ U σ r b t) = mean (ρ s) U * exp (b*s) := by
  let η := fun t : ℝ => exp (b*t)
  have hη : ContDiff ℝ ∞ η := by unfold η; fun_prop
  have hd (t : ℝ) : deriv η t = b * η t := by
    simpa only [η, mul_one, mul_comm] using (((hasDerivAt_id' t).const_mul b).exp).deriv
  let M := particleLaw (base N d) ρ s
  haveI : IsFiniteMeasure M := particleLaw_finite hp.measurable hp.nonneg
    (fun q hq => hp.mass q (Icc_subset_Icc_right hs.2 hq))
  have h₀ : (∫ x, ρ 0 x * U x ∂base N d) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) h.centered
    filter_upwards [hp.initial_law] with x hx
    simp only [hx, one_mul]
  let g := fun z : ℝ × (Fin N → Cell d) =>
    U z.2 * (b * η z.1) + σ * (-r * U z.2 * η z.1)
  let f := fun z : ℝ × (Fin N → Cell d) => forceSquare U z.2 * η z.1
  have hg : Integrable g M := by
    have hu := h.test.1.continuous
    apply continuous_particle_integrable
    unfold g
    fun_prop
  have hf : Integrable f M := continuous_particle_integrable
    (((forceSquare_test h.test).1.continuous.comp continuous_snd).mul
      (hη.continuous.comp continuous_fst))
  have hb : (∫ z, g z + f z ∂M) = mean (ρ s) U * η s := by
    rw [integral_add hg hf]
    have hx := h.toReversibleInteraction.equation (ρ := ρ) he (hp.equation_at s hs) hη
    dsimp only at hx
    simp only [hd, h.laplacian, h₀, zero_mul, add_zero] at hx
    exact hx
  obtain ⟨ha,hi⟩ := particleLaw_integral hs.1 hp.measurable hp.nonneg (hg.add hf)
  have hx : EqOn (fun t => ∫ x, ρ t x * (g (t,x) + f (t,x)) ∂base N d)
      (speed ρ U σ r b) (uIcc 0 s) := by
    rw [uIcc_of_le hs.1]
    intro t ht
    have hm := integrable_of_integral_eq_one (hp.mass t (Icc_subset_Icc_right hs.2 ht))
    have hu := (JointPeriodicTest.observable h.test).weighted hm
    have hv := h.force_observable.weighted hm
    have hpt (x : Fin N → Cell d) :
        ρ t x * (g (t,x) + f (t,x)) = η t * ((b - σ*r) * (ρ t x * U x) +
          ρ t x * forceSquare U x) := by
      unfold g f
      ring
    dsimp only
    simp_rw [hpt]
    rw [integral_const_mul, integral_add (hu.const_mul _) hv, integral_const_mul]
    rfl
  refine ⟨hi.congr (hx.mono uIoc_subset_uIcc), ?_⟩
  exact (intervalIntegral.integral_congr hx).symm.trans (ha.symm.trans hb)

end RepulsivePotential

end JabinWang
