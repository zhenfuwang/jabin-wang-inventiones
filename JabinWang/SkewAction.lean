import JabinWang.SkewWeakHeat

/-!
# Weak pairing of the skew current with logarithmic gradients
-/

namespace JabinWang

open MeasureTheory Filter Set Inviscid
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

namespace Potential

variable (A : Potential d)

theorem gradient_integrable (hg : RegularGradient g C t) (hs : s ≤ t)
    (hq : GradientSlab q w e s) (i : Fin N) (j : Fin d) :
    Integrable (fun z => ⟪w i z,e j⟫ * g z.1 j (z.2 i))
      (configurationMeasure (torusVolume d) N s) := by
  have ht : ∀ᵐ z ∂configurationMeasure (torusVolume d) N s, z.1 ∈ Icc 0 t :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      fun _ hq => Icc_subset_Icc_right hs (Ioc_subset_Icc_self hq))
  exact ((hq.data i).gradient.inner_const (e j)).mul_of_top_left
    (memLp_top_of_bound ((hg.measurable j).comp (timePosition_measurable i)).aestronglyMeasurable
      C (ht.mono fun z hz => hg.bound z.1 hz j _))

theorem action_split (hg : RegularGradient g C t) (hs : s ≤ t)
    (hq : GradientSlab q w e s) (σ : ℝ) :
    gradientAction w e (A.flux σ g) s =
      σ * gradientAction w e g s + gradientAction w e (A.flux 0 g) s := by
  have he (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) :
      ⟪w i z,e j⟫ * A.flux σ g z.1 j (z.2 i) =
        σ * (⟪w i z,e j⟫ * g z.1 j (z.2 i)) + ⟪w i z,e j⟫ * A.flux 0 g z.1 j (z.2 i) := by
    simp only [flux,act,zero_mul,zero_add,mul_add,mul_left_comm σ]
  simp only [gradientAction,he,integral_add
    ((gradient_integrable hg hs hq _ _).const_mul σ)
    (gradient_integrable (A.regular hg 0) hs hq _ _),integral_const_mul,Finset.mul_sum,
    Finset.sum_add_distrib]

theorem log_integral (he : Orthonormal ℝ e) (hr : RegularDensity p g c B C)
    (hp : LipschitzTest p a g C) (hc : 0 < c)
    (hw : DivergencePath (A.flux σ g) (fun z => a z - b z) (A.limitBound σ C) t)
    (hs : s ∈ Icc 0 t) (hq : GradientSlab q w e s)
    (ha : ∀ i, Integrable ((fun z => a z / p z) ∘ timePosition i)
      (particleLaw (jointVolume N d) q s))
    (hb : ∀ i, Integrable (logHeat e σ p b g ∘ timePosition i)
      (particleLaw (jointVolume N d) q s)) :
    (∫ z, movingSum N (fun x => a x / p x) z ∂particleLaw (jointVolume N d) q s) +
      gradientAction w e (A.flux σ (quotientGradient p g)) s =
      ∫ z, movingSum N (logHeat e σ p b g) z ∂particleLaw (jointVolume N d) q s := by
  have hl := A.log_path he hp hc hr.lower hr.slices hw
  have hu := hl.integral hs hq (fun i => (ha i).sub (hb i))
  rw [moving_sub,integral_sub (moving_integrable ha) (moving_integrable hb)] at hu
  linarith

end Potential

end Skew

end

end JabinWang
