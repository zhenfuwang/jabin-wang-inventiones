import JabinWang.SingularInteraction
import JabinWang.SingularDiffusion
import JabinWang.SingularBalance
import JabinWang.EnergyEstimate

/-!
# Quantitative control of the energy derivative with singular kernels
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace SingularFlow
open Inviscid

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {κ : KernelDistribution d}
  {s t T τ σ c b B C B' C' M L : ℝ}
  {r v₀ : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p q : Cell d → ℝ} {P Q V W : Fin d → Cell d → ℝ}

open FlowEnergy

variable {α : ℝ}

noncomputable def growth (κ : KernelDistribution d) (f : Cell d → ℝ)
    (α C B' C' : ℝ) :=
  divergenceSize f + negativeNorm (kernelDiv κ) * (d*C) + d * (coefficient κ B' C' ^ 2 / α)

theorem growth_nonneg (κ : KernelDistribution d) (f : Cell d → ℝ)
    (hα : 0 < α) (hC : 0 ≤ C) (B' C' : ℝ) : 0 ≤ growth κ f α C B' C' :=
  add_nonneg (add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (negativeNorm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC))) (by positivity)

theorem transport (hp : Slice p P B C) (hq : Slice q Q B' C') (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hα : 0 < α) :
    2 * (∫ x, (-adv p P (velocity κ F e p) (divergence κ f p) x -
      -adv q Q (velocity κ F e q) (divergence κ f q) x) * (p x - q x) ∂torusVolume d) ≤
      growth κ f α C B' C' * squareGap (torusVolume d) p q + α * gradientGap P Q := by
  have ha := hp.difference hq (velocity_divergence hp hC he hF hk hd)
    (velocity_divergence hq hC' he hF hk hd)
  have hb := div_term (hp.sub hq) (div_bound hp hC hF hd)
  have hi := interaction_bound hp hq hk hd F e f
  have hu := absorb hα hp hq (coefficient κ B' C')
  dsimp only at ha
  unfold squareGap at hu
  rw [ha,growth,squareGap,add_mul]
  linarith only [hb,hi,hu]

private theorem combine {x y H G A D : ℝ}
    (hx : 2*x ≤ A*H + α*G) (hy : -2*y + (2*τ-α)*G ≤ D) :
    2*(x-y) + 2*(τ-α)*G ≤ A*H+D := by
  linarith

section
variable {u v : ℝ × Cell d → ℝ} {g h : ℝ → Fin d → Cell d → ℝ}

theorem rate_bound (hp : RegularDensity u g c B C) (hq : RegularDensity v h b B' C')
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hα : 0 < α) (τ σ t : ℝ) :
    derivative κ F f e u v g h τ σ t + 2*(τ-α)*gradientGap (g t) (h t) ≤
      growth κ f α C B' C' * energy u v t + d * penalty α τ σ C' := by
  have hu := Slice.of_regular hp t
  have hv := Slice.of_regular hq t
  have ha := transport hu hv hC hC' he hF hk hd hα
  have hb := diffusion hu hv hα τ σ
  have hr := combine ha hb
  simp only [derivative,work,source,pair,coord,energy,
    show Function.curry u t = (fun x => u (t,x)) from rfl,
    show Function.curry v t = (fun x => v (t,x)) from rfl]
  exact hr

/-- The free parameter allocates the available dissipation between the
coefficient of the squared error and the integrated gradient error. -/
theorem estimate (a : OrthonormalBasis (Fin d) ℝ E)
    (hp : RegularDensity u g c B C) (hq : RegularDensity v h b B' C') (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hF : BoundedDivergence F f a) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hT : 0 < T) (he : InteriorFluxEquation κ F (Function.curry u) a τ T)
    (he' : InteriorFluxEquation κ F (Function.curry v) a σ T)
    (hα : 0 < α) (hτ : α ≤ τ) (ht : t ∈ Icc 0 T) :
    energy u v t + 2*(τ-α)*integratedGap g h t ≤
      FlowEnergy.upper d (growth κ f α C B' C') (penalty α τ σ C') t (energy u v 0) := by
  have hb := energy_balance a hp hq hC hC' hF hk hd hT he he'
  have hr := rate_bound hp hq hC hC' a.orthonormal hF hk hd hα τ σ
  have h₀ := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hτ)
  exact with_dissipation hb (gap_integrable hp hq hT.le) (fun _ => gap_nonneg _ _) h₀
    (growth_nonneg κ f hα hC B' C') (ae_of_all _ hr) ht

end

end SingularFlow

end JabinWang
