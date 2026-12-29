import JabinWang.JFA.EntropyTrace
import JabinWang.TensorMarginal
import JabinWang.MeanMarginal

/-!
# Strong marginal bounds on an infinite volume phase space

Change the base measure to the one-particle reference probability law.
The marginal of the likelihood is the likelihood of the marginal, in
the sense of the multiplication identity below. This also works when
the reference density vanishes.
-/

namespace JabinWang.JFA

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SigmaFinite m]
  {N k : ℕ} {p : (Fin N → Z) → ℝ} {q : Z → ℝ}

/-- Product change of measure for a finite set of unobserved labels. -/
theorem Density.product_integral (hq : Density m q) {ι : Type*} [Fintype ι]
    (g : (ι → Z) → ℝ) :
    (∫ z, g z ∂Measure.pi fun _ => lawOfDensity m q) =
      ∫ z, (∏ i, q (z i)) * g z ∂Measure.pi fun _ => m := by
  haveI := hq.probability
  have hn (z : ι → Z) : 0 ≤ ∏ i, q (z i) := Finset.prod_nonneg fun _ _ => hq.nonneg _
  have hm : Measurable (fun z : ι → Z => ∏ i, q (z i)) :=
    Finset.measurable_prod (f := fun i (z : ι → Z) => q (z i)) Finset.univ fun i _ =>
      hq.measurable.comp (measurable_pi_apply i)
  have hl : Measure.pi (fun _ : ι => lawOfDensity m q) =
      lawOfDensity (Measure.pi fun _ => m) (fun z : ι → Z => ∏ i, q (z i)) := by
    refine Measure.pi_eq fun s hs => ?_
    have hi : Integrable (fun z : ι → Z => ∏ i, q (z i))
        (Measure.pi fun i => m.restrict (s i)) :=
      Integrable.fintype_prod (f := fun _ => q) fun _ => hq.integrable.integrableOn
    rw [lawOfDensity, lawOfDensity, withDensity_apply _ (MeasurableSet.univ_pi hs),
      Measure.restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
      integral_fintype_prod_eq_prod (fun _ : ι => q),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg hq.nonneg)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [withDensity_apply _ (hs i)]
    exact ofReal_integral_eq_lintegral_ofReal hq.integrable.integrableOn
      (ae_of_all _ hq.nonneg)
  rw [hl, density_integral hm (ae_of_all _ hn)]

theorem split_preserving (m : Measure Z) [SigmaFinite m] (a : Fin k ↪ Fin N) :
    MeasurePreserving (splitParticles a) (iid m N)
      ((iid m k).prod (Measure.pi fun _ => m)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ => m)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin N => m) (splitLabels a)).symm

/-- Density relative to the tensor reference. -/
def likelihood (p : (Fin N → Z) → ℝ) (q : Z → ℝ) (z : Fin N → Z) :=
  p z / productDensity N q z

variable (hq : Density m q) (h : DominatedDensities (iid m N) p (productDensity N q))

include hq h

theorem marginal_likelihood (a : Fin k ↪ Fin N) :
    marginalDensity m a p =ᵐ[iid m k] fun y =>
      productDensity k q y * marginalDensity (lawOfDensity m q) a (likelihood p q) y := by
  have hc := (split_preserving m a).symm.quasiMeasurePreserving.ae h.cancel
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with y hy
  unfold marginalDensity
  rw [hq.product_integral, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hy] with z hz
  rw [← mul_assoc, ← split_productDensity]
  exact hz.symm

theorem marginal_l1_likelihood (a : Fin k ↪ Fin N) :
    eLpNorm (marginalDensity m a p - productDensity k q) 1 (iid m k) =
      eLpNorm (marginalDensity (lawOfDensity m q) a (likelihood p q) -
        productDensity k (fun _ => 1)) 1 (iid (lawOfDensity m q) k) := by
  haveI := hq.probability
  have hm := measurable_marginalDensity (lawOfDensity m q) a
    (show Measurable (likelihood p q) from h.left.div h.right)
  have hm' : Measurable (fun x : Fin k → Z => ‖(marginalDensity (lawOfDensity m q) a (likelihood p q) -
      productDensity k (fun _ : Z => 1) : (Fin k → Z) → ℝ) x‖ₑ) :=
    (hm.sub (measurable_productDensity k (measurable_const (a := (1:ℝ))))).enorm
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm, ← hq.tensor_law,
    lawOfDensity, lintegral_withDensity_eq_lintegral_mul (iid m k)
      (hq.tensor k).measurable.ennreal_ofReal hm']
  refine lintegral_congr_ae ?_
  filter_upwards [marginal_likelihood hq h a] with y hy
  simp only [Pi.sub_apply, Pi.mul_apply, hy, show productDensity k (fun _ : Z => (1 : ℝ)) y = 1
    by simp [productDensity], ← Real.enorm_of_nonneg ((hq.tensor k).nonneg y), ← enorm_mul,
    mul_sub, mul_one]

theorem likelihood_kl :
    particleKL m p q = particleKL (lawOfDensity m q) (likelihood p q) (fun _ => 1) := by
  have he : productDensity N (fun _ : Z => (1 : ℝ)) = (fun _ => 1) := by
    funext z
    simp [productDensity]
  unfold particleKL
  change densityKL (iid m N) p _ / _ =
    densityKL (iid (lawOfDensity m q) N) _ _ / _
  rw [he, ← hq.tensor_law, h.relative]
  rfl

omit h in
theorem likelihood_exchangeable (he : ExchangeableDensity m p) :
    ExchangeableDensity (lawOfDensity m q) (likelihood p q) := by
  intro e
  change _ =ᵐ[iid (lawOfDensity m q) N] _
  rw [← hq.tensor_law]
  apply (ae_withDensity_iff (hq.tensor N).measurable.ennreal_ofReal).mpr
  filter_upwards [he e, productDensity_exchangeable m q N e] with z hp hq _
  exact congrArg₂ (· / ·) hp hq

/-- Sharp Pinsker bound for each fixed list of labels. -/
theorem marginal_bound (hk : 0 < k) (he : ExchangeableDensity m p) :
    marginalError m k p q ≤ (2 * k * particleKL m p q) ^ (1 / 2 : ℝ) := by
  haveI := hq.probability
  have hn := h.ratio_nonneg
  have hm := h.ratio_mass
  rw [hq.tensor_law] at hn hm
  rw [likelihood_kl hq h]
  apply iSup_le
  intro a
  rw [marginal_l1_likelihood hq h a]
  exact (marginal_le_error a).trans ((likelihood_exchangeable hq he).marginalError_le
    hk hn hm (h.left.div h.right) (fun _ => one_pos) measurable_const (by simp))

/-- With arbitrary labelling the bound holds for the root mean square
of the L¹ errors over all ordered selections without replacement. -/
theorem rms_bound (hk : 0 < k) (hle : k ≤ N) :
    rmsMarginalError m k p q ≤ (2 * k * particleKL m p q) ^ (1 / 2 : ℝ) := by
  haveI := hq.probability
  have hn := h.ratio_nonneg
  have hm := h.ratio_mass
  rw [hq.tensor_law] at hn hm
  rw [likelihood_kl hq h]
  refine le_trans (b := rmsMarginalError (lawOfDensity m q) k (likelihood p q)
    (fun _ => 1)) ?_ (rmsMarginalError_le hk hle hn hm (h.left.div h.right)
    (fun _ => one_pos) measurable_const (by simp))
  unfold rmsMarginalError coverError
  refine le_of_eq ?_
  congr 3
  funext a
  exact congrArg (· ^ 2) (marginal_l1_likelihood hq h a)

end
end JabinWang.JFA
