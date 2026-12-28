import JabinWang.PeriodicCoordinateCurrent
import JabinWang.PotentialCurrent

/-!
# Vanishing transverse currents on all positive time prefixes
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

variable {μ ν : ℝ → Config N d → ℝ} {v : Fin N → SpaceTime N d → E}
  {G : Cell d → E} {f' : Cell d → ℝ} {θ : ℝ}

variable {A : (Config N d → ℝ) → Prop} {ξ : ℝ → Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d}

theorem action_moving {g : SpaceTime N d → ℝ} (e : Fin d → E) (G : Cell d → E)
    (i : Fin N) (z : SpaceTime N d) :
    ⟪G (z.2 i), (movingTest e g).grad i z⟫ =
      fieldAction e G i (fun x => g (z.1,x)) z.2 := by
  simp only [fieldAction,fieldComponent,movingTest,configurationTest,inner_sum,
    real_inner_smul_right, jointPartial,mul_comm]

/-- The only current hypothesis is first-power integrability under the
given joint law. This also covers fields with no second moment. -/
theorem null_of_coordinates (hm : Measurable (Function.uncurry ρ)) (hp : ∀ t x, 0 ≤ ρ t x)
    (hG : BoundedDivergence G 0 e) (hz : ∀ j, fieldComponent G e (c j) =ᵐ[torusVolume d] 0)
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 T), UniformComplement c (ρ t))
    (hi : ParticleCurrent ρ G T) (ht : t ∈ Icc 0 T) : NullCurrent ρ e G t := by
  intro g hg
  let m := particleLaw (base N d) ρ t
  let J := fun i (z : SpaceTime N d) => ⟪G (z.2 i), (movingTest e g).grad i z⟫
  have hj (i) (_ : i ∈ Finset.univ) : Integrable (J i) m :=
    integrable_inner_of_top ((hi i).mono_measure (particleLaw_mono _ _ ht.2)) (hg.grad_top e i)
  refine ⟨integrable_finset_sum _ hj,?_⟩
  rw [integral_finset_sum _ hj]
  apply Finset.sum_eq_zero
  intro i hmem
  have hy := (density_integrable (μ := (volume.restrict (Ioc 0 t)).prod (base N d)) hm
    (ae_of_all _ fun z => hp z.1 z.2) (J i)).mp (hj i hmem)
  rw [(particleLaw_integral ht.1 hm hp (hj i hmem)).1]
  refine Eq.trans (intervalIntegral.integral_congr_ae_restrict (g := fun _ => 0) ?_) (by simp)
  rw [uIoc_of_le ht.1]
  filter_upwards [hy.prod_right_ae,ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hc] with s hs h
  simp only [J,action_moving,Function.uncurry_apply_pair] at hs ⊢
  exact h.current hG hz (hg.slice s) i hs

theorem potential_current (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (h : Proposition1Solution p ρ w e₀ F f κ θ σ T)
    (ht : 0 ≤ T) (hσ : 0 < σ) (hi : absoluteKL (base N d) p ≠ ∞)
    (hG : BoundedDivergence G 0 e₀) (ha : AbsolutePotential (fun x => ‖G x‖)) :
    ParticleCurrent ρ G T := by
  have hn := norm_le_sum_abs_inner_of_expansion e₀.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e₀.sum_repr' v).symm)
  have hg := hG.distributional.tests.integrable_norm measurable_id hG.measurable hn
  have hi' := (densityKL_congr h.initial_law (ae_eq_refl _)).trans_ne hi
  have hx := h.testing hσ e₀.orthonormal hi' h.nonneg h.mass
  have hf := (h.nine T (right_mem_Icc.mpr ht)).1.fisher
  intro i
  have hm := hG.measurable.comp_measurable (show Measurable (fun z : SpaceTime N d => z.2 i)
    by fun_prop)
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp
    (hx.integrable_potential ht e₀.orthonormal hf hG.measurable.norm.measurable hg
      (fun a x => congrArg norm (hG.periodic a x)) ha i)

end PeriodicFlow

end JabinWang
