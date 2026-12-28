import JabinWang.PeriodicCoordinateAnnihilation

/-!
# Transferring first moments under nonuniform projected densities
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d} {u v : Config N m → ℝ}
  {ε : ℝ} {i : Fin N} {j : Fin d}

theorem UniformComplement.truncated_pair (h : UniformComplement c p)
    (hf : Integrable φ (base N d)) (hg : Integrable ψ (base N d))
    (he : ∀ v, JointPeriodicTest v → Retained c v →
      (∫ x, φ x * v x ∂base N d) = ∫ x, ψ x * v x ∂base N d) (n : ℕ) :
    (∫ x, min (p x) (n:ℝ) * φ x ∂base N d) =
      ∫ x, min (p x) (n:ℝ) * ψ x ∂base N d := by
  obtain ⟨u,hm,hp,_,hu⟩ := h
  let v := fun y => min (u y) (n:ℝ)
  have hv : BoundedObservable v := by
    refine ⟨hm.min measurable_const,n,fun y => ?_⟩
    rw [abs_of_nonneg (show 0 ≤ v y from le_min (hp _) (by positivity))]
    exact min_le_right _ _
  have hz := zero_on_bounded_projection (c := c) (hf.sub hg) (fun w hw => by
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub ((project_test c hw).weighted hf) ((project_test c hw).weighted hg),
      he _ (project_test c hw) (project_retained c w),sub_self]) hv
  have ha := hv.comp (project_measure c (N := N)).measurable
  have hq (a : Config N d → ℝ) :
      (∫ x, min (p x) (n:ℝ) * a x ∂base N d) =
        ∫ x, a x * v (project c x) ∂base N d := by
    refine integral_congr_ae (hu.mono fun x hx => ?_)
    simp only [hx,v,mul_comm]
  rw [hq,hq,← sub_eq_zero,← integral_sub (ha.weighted hf) (ha.weighted hg)]
  simpa only [Pi.sub_apply,sub_mul] using hz

/-- A nonnegative observable may be replaced by any integrable function
with the same pairings on retained tests. Truncation is on the density,
so no uniform bound on it is needed even near time zero. -/
theorem integrable_of_projection (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x) (hu : ∀ᵐ s ∂volume.restrict (Icc 0 T), UniformComplement c (ρ s))
    (hf : Integrable φ (base N d)) (hfm : Measurable φ) (hn : ∀ x, 0 ≤ φ x)
    (hg : Integrable ψ (base N d))
    (he : ∀ v, JointPeriodicTest v → Retained c v →
      (∫ x, φ x * v x ∂base N d) = ∫ x, ψ x * v x ∂base N d)
    (hi : Integrable (fun z => ψ z.2) (particleLaw (base N d) ρ T)) :
    Integrable (fun z => φ z.2) (particleLaw (base N d) ρ T) := by
  let m := (volume.restrict (Ioc 0 T)).prod (base N d)
  have hρ : ∀ᵐ z ∂m, 0 ≤ Function.uncurry ρ z := ae_of_all _ fun z => hp z.1 z.2
  rw [show particleLaw (base N d) ρ T = lawOfDensity m (Function.uncurry ρ) from rfl,
    density_integrable hm hρ] at hi ⊢
  let F := fun (a : Config N d → ℝ) (n : ℕ) (z : SpaceTime N d) =>
    min (ρ z.1 z.2) (n:ℝ) * a z.2
  have hj {a} (ha : Integrable a (base N d)) (n : ℕ) : Integrable (F a n) m := by
    have hb := ha.comp_snd (volume.restrict (Ioc (0:ℝ) T))
    refine (hb.norm.const_mul (n:ℝ)).mono'
      ((hm.min measurable_const).aestronglyMeasurable.mul hb.1) (ae_of_all _ fun z => ?_)
    simp only [F,norm_mul,Real.norm_of_nonneg (le_min (hp z.1 z.2) (Nat.cast_nonneg n))]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  refine (fatou_bound (hj hf) (fun n => ae_of_all _ fun z =>
    mul_nonneg (le_min (hp z.1 z.2) (Nat.cast_nonneg n)) (hn _))
    (hm.mul (hfm.comp measurable_snd)) ?_ (B := ∫ z, ‖Function.uncurry ρ z * ψ z.2‖ ∂m) ?_).1
  · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ρ z.1 z.2))]
      with n hn'
    simp only [F,Function.uncurry,Function.comp_apply,min_eq_left hn']
  · intro n
    have hx : (∫ z, F φ n z ∂m) = ∫ z, F ψ n z ∂m := by
      rw [integral_prod _ (hj hf n),integral_prod _ (hj hg n)]
      exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hu).mono
        fun _ hs => hs.truncated_pair hf hg he n)
    rw [hx]
    refine integral_mono (hj hg n) hi.norm fun z => (le_abs_self _).trans ?_
    simp only [F,abs_mul,abs_of_nonneg (le_min (hp z.1 z.2) (Nat.cast_nonneg n)),
      Function.uncurry,norm_mul,Real.norm_of_nonneg (hp z.1 z.2),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)

end PeriodicFlow

end JabinWang
