import JabinWang.SingularDivergence
import JabinWang.SingularFlux
import JabinWang.EnergyBalance

/-!
# A locally integrable transport source for distributional interactions
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace SingularFlow
open Inviscid

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {κ : KernelDistribution d}
  {s t T τ σ c b B C B' C' M L : ℝ}
  {r v : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p q : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}

open FlowEnergy

noncomputable def source (κ : KernelDistribution d) (F : Cell d → E) (f : Cell d → ℝ)
    (e : Fin d → E) (p : ℝ × Cell d → ℝ) (P : ℝ → Fin d → Cell d → ℝ)
    (z : ℝ × Cell d) :=
  -adv (Function.curry p z.1) (P z.1) (velocity κ F e (Function.curry p z.1))
    (divergence κ f (Function.curry p z.1)) z.2

theorem measurable (hp : RegularDensity p P c B C)
    (hF : BoundedDivergence F f e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    Measurable (source κ F f e p P) := by
  have hw (t) : TorusW11 (Function.curry p t) (P t) := (hp.slices t).toTorusW11
  have hv (j) : Measurable
      (fun z : ℝ × Cell d => velocity κ F e (Function.curry p z.1) j z.2) := by
    unfold velocity
    exact ((hF.measurable.inner (stronglyMeasurable_const (b := e j))).measurable.comp
      measurable_snd).add (measurable_convolution hw hp.measurable hk j)
  have hf : Measurable (fun z : ℝ × Cell d => divergence κ f (Function.curry p z.1) z.2) := by
    unfold divergence
    exact (hF.div_measurable.comp measurable_snd).add (measurable_convolution hw hp.measurable hd ())
  unfold source adv
  simp only [Function.curry_apply]
  exact ((Finset.measurable_sum _ fun j _ => (hv j).mul (hp.measurable j)).add
    (hp.continuous.measurable.mul hf)).neg

/-- A common bound for a family of densities. It uses just the
uniform density and gradient bounds and the distribution norms. -/
noncomputable def sourceConstant (κ : KernelDistribution d) (f : Cell d → ℝ) (B C : ℝ) :=
  (∑ _j : Fin d, (1 + negativeNorm κ * (d*C)) * C) +
    B * (divergenceSize f + negativeNorm (kernelDiv κ) * (d*C))

theorem uniform_source_bound (hp : RegularDensity p P c B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    ∀ᵐ z ∂cellTimeVolume d, ‖source κ F f e p P z‖ ≤
      sourceConstant κ f B C * (1 + ‖F z.2‖) := by
  let U := negativeNorm κ * (d*C)
  let H := negativeNorm (kernelDiv κ) * (d*C)
  have hU : 0 ≤ U := mul_nonneg (negativeNorm_nonneg _) (by positivity)
  have hH : 0 ≤ H := mul_nonneg (negativeNorm_nonneg _) (by positivity)
  have hB := (norm_nonneg _).trans (hp.bounded 0)
  have hD : 0 ≤ divergenceSize f := ENNReal.toReal_nonneg
  unfold sourceConstant
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hF.distributional.div_bound] with z hz
  have hf := norm_nonneg (F z.2)
  have h₁ : 1 ≤ 1 + ‖F z.2‖ := le_add_of_nonneg_right hf
  have hs := Slice.of_regular hp z.1
  unfold source adv
  rw [norm_neg,add_mul,sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (sum_le_sum fun j _ => ?_)) ?_)
  · rw [norm_mul,mul_right_comm (1+U)]
    refine mul_le_mul ?_ (hp.grad_bound j z) (norm_nonneg _)
      (mul_nonneg (add_nonneg zero_le_one hU) (zero_le_one.trans h₁))
    have hh := norm_inner_le_norm (𝕜 := ℝ) (F z.2) (e j)
    rw [he.norm_eq_one, mul_one] at hh
    unfold velocity
    refine (norm_add_le _ _).trans ((add_le_add hh (slice_bound hs hk hC j z.2)).trans ?_)
    rw [add_mul,one_mul]
    exact add_le_add (le_add_of_nonneg_left zero_le_one) (le_mul_of_one_le_right hU h₁)
  · rw [norm_mul]
    refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg hB (add_nonneg hD hH)) h₁)
    unfold divergence
    exact mul_le_mul (hp.bounded z) ((norm_add_le _ _).trans
      (add_le_add hz (slice_bound hs hd hC () z.2))) (norm_nonneg _) hB

theorem source_bound (hp : RegularDensity p P c B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    ∃ R : ℝ, ∀ᵐ z ∂cellTimeVolume d, ‖source κ F f e p P z‖ ≤ R * (1 + ‖F z.2‖) :=
  ⟨_, uniform_source_bound hp hC he hF hk hd⟩

theorem control (a : OrthonormalBasis (Fin d) ℝ E)
    (hp : RegularDensity p P c B C) (hC : 0 ≤ C)
    (hF : BoundedDivergence F f a) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    ∃ R, SourceControl F (source κ F f a p P) R := by
  have hn := norm_le_sum_abs_inner_of_expansion a.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (a.sum_repr' v).symm)
  have hi := hF.distributional.externalField.locallyIntegrable_norm hF.distributional.tests hn
  obtain ⟨R,hb⟩ := source_bound hp hC a.orthonormal hF hk hd
  have hm := measurable hp hF hk hd
  refine ⟨R,hm,?_,hb⟩
  have hu := (locallyIntegrable_const (1 : ℝ) (μ := cellTimeVolume d)).add (local_snd hi)
  exact (hu.smul R).mono hm.aestronglyMeasurable (hb.mono fun z hz => hz.trans (le_abs_self _))

end SingularFlow

end JabinWang
