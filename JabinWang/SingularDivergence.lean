import JabinWang.SingularPairing

/-!
# Weak divergence of the singular drift on Lipschitz slices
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
  {p q : Cell d → ℝ} {P Q V W : Fin d → Cell d → ℝ}

open FlowEnergy

noncomputable def velocity (κ : KernelDistribution d) (F : Cell d → E)
    (e : Fin d → E) (p : Cell d → ℝ) (j : Fin d) (x : Cell d) :=
  ⟪F x,e j⟫ + kernelConvolution κ j p x

noncomputable def divergence (κ : KernelDistribution d) (f p : Cell d → ℝ) (x : Cell d) :=
  f x + kernelConvolution (kernelDiv κ) () p x

private theorem smooth_divergence (hp : PeriodicTest p) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    RelativeFlow.Divergence (velocity κ F e p) (divergence κ f p) := by
  let r : ℝ → Cell d → ℝ := fun _ => p
  have hs : ContDiff ℝ ∞ (Function.uncurry r) := hp.1.comp contDiff_snd
  obtain ⟨M,_,hm⟩ := SmoothReference.spatial_of_slices (r := r) 1 hs (fun _ => hp)
  obtain ⟨t,ht,ht'⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hm)).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr zero_lt_one)
  have h := (kernelSplit_chosen hk hd).velocity_divergence (r := r) (P := classicalFields r)
    (q := t) (ht (Set.Ioo_subset_Icc_self ht')) he hF
  have hv : velocity κ F e p = torusVelocity κ F r e t :=
    funext fun j => funext fun x => (velocity_eq he F κ r t j x).symm
  rw [hv]
  exact ⟨h.1,h.2.1,h.2.2⟩

/-- Spatial regularization preserves the uniform bound on the
convolutions. Passing to the limit in the integrated identity avoids
differentiating either singular convolution at a point. -/
theorem velocity_divergence (hp : Slice p P B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    RelativeFlow.Divergence (velocity κ F e p) (divergence κ f p) := by
  have hi (j : Fin d) : Integrable (fun x => ⟪F x,e j⟫) (torusVolume d) :=
    hF.distributional.tests.integrable_inner measurable_id j
  have hf := hF.div_mem.integrable le_top
  refine ⟨fun j => (hi j).add (slice_integrable hp hk hC j),
    hf.add (slice_integrable hp hd hC ()),?_⟩
  intro φ hφ
  have hl := pairing_limit hp hd hC () hf hφ
  have hr := (tendsto_finset_sum univ fun j _ =>
    pairing_limit hp hk hC j (hi j) (hφ.partial j)).neg
  exact tendsto_nhds_unique_of_eventuallyEq hl hr (Eventually.of_forall fun n =>
    (smooth_divergence (hp.toTorusW11.test n) he hF hk hd).test _ hφ)

theorem div_bound (hp : Slice p P B C) (hC : 0 ≤ C) (hF : BoundedDivergence F f e)
    (hd : NegSobolev (kernelDiv κ)) :
    ∀ᵐ x ∂torusVolume d, |divergence κ f p x| ≤
      divergenceSize f + negativeNorm (kernelDiv κ) * (d*C) := by
  filter_upwards [ae_restrict_of_ae hF.distributional.div_bound] with x hx
  exact (abs_add_le _ _).trans (add_le_add hx (slice_bound hp hd hC () x))

end SingularFlow

end JabinWang
