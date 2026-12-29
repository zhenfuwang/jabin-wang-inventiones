import JabinWang.JFA.FiniteEntropy
import JabinWang.TensorMarginal

/-!
# Independent initial particles

An essentially bounded one-particle density with one positive power
moment supplies all the particle hypotheses for Proposition 1.
The logarithm of the product is split only under its own probability
law, which gives each zero-density set mass zero.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ ν : Measure (Phase V)} {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
    {f : Phase V → ℝ} {X G : Phase V → V} {q : ℝ → Phase V → ℝ}
    {Y : Point V → V} {S : ℝ → Phase V → V}
    {u : ∀ n : ℕ, (Fin n → Phase V) → ℝ}
    {P : ∀ n : ℕ, ℝ → (Fin n → Phase V) → ℝ}
    {U : ∀ n : ℕ, ℝ → (Fin n → Phase V) → Fin n → V}
    {K : V → V → V} {B : ∀ n : ℕ, Boundary (Fin n → Phase V)}
    {τ : ℕ → ℝ} {r σ T δ θ : ℝ}

variable [SigmaFinite μ]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem Density.tensor_entropy (hf : Density μ f)
    (hi : Integrable (fun z => f z * Real.log (f z)) μ) (hn : 0 < N) :
    Integrable (fun z => productDensity N f z * Real.log (productDensity N f z)) (iid μ N) := by
  haveI := hf.probability
  apply ((hf.tensor N).weighted (fun z => Real.log (productDensity N f z))).mp
  rw [hf.tensor_law]
  have he (i : Fin N) := (measurePreserving_eval (fun _ : Fin N => lawOfDensity μ f)
    i).quasiMeasurePreserving.ae hf.positive_ae
  refine ((integrable_tensor_sum_iff (g := fun z => Real.log (f z)) hn).mpr
    ((hf.weighted _).mpr hi)).congr ?_
  filter_upwards [ae_all_iff.mpr he] with z hz
  exact (log_productDensity hz).symm

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem Density.tensor_moment (hf : Density μ f)
    (hi : Integrable (phaseMoment r) (lawOfDensity μ f)) (hn : 0 < N) :
    Integrable (particleMoment r) (lawOfDensity (iid μ N) (productDensity N f)) ∧
      (∫ z, particleMoment r z ∂lawOfDensity (iid μ N) (productDensity N f)) =
        (∫ z, phaseMoment r z ∂lawOfDensity μ f) * N := by
  haveI := hf.probability
  rw [hf.tensor_law,mul_comm]
  exact ⟨(integrable_tensor_sum_iff hn).mpr hi,integral_tensor_sum hi N⟩

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem Density.tensor_relative (hf : Density μ f) (N : ℕ) :
    particleKL μ (productDensity N f) f = 0 := by
  have h := hf.tensor N
  have he := (densityKL_eq_zero_iff h.ae_nonneg h.ae_nonneg h.mass h.mass).mpr (ae_eq_refl _)
  rw [particleKL,he,ENNReal.zero_div]

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem VanishingStart.tensor (hf : Density μ f) {C k : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (hg : ∀ᵐ z ∂μ, phaseScore f X G z ≤ C * (1 + ‖z.1‖^k + ‖z.2‖^k))
    (hi : Integrable (phaseMoment k) (lawOfDensity μ f)) :
    VanishingStart μ f X G (fun n => productDensity n f) τ := by
  refine Or.inr ⟨k,hk,C,hC,(∫ z, phaseMoment k z ∂lawOfDensity μ f),hg,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ⟨(hf.tensor_moment hi hn).1,(hf.tensor_moment hi hn).2.le⟩

variable [ν.IsAddHaarMeasure]

theorem SobolevDatum.initial_family (hf : SobolevDatum μ ν f X G δ) (hm : μ ≤ ν)
    (hr : 0 < r) (hi : Integrable (phaseMoment r) (lawOfDensity μ f))
    (ht : ∀ n, 0 < n → 0 ≤ τ n) (hs : Tendsto τ atTop (𝓝 σ)) :
    InitialFamily μ f (fun n => productDensity n f) τ σ r := by
  have h := hf.density.entropy_of_moment hm hf.bounded hr hi
  refine ⟨hr,fun n _ => hf.density.tensor n,fun _ hn => hf.density.tensor_entropy h hn,
    fun _ hn => (hf.density.tensor_moment hi hn).1,ht,hs,?_⟩
  simp only [hf.density.tensor_relative]
  exact tendsto_const_nhds


end
end JabinWang.JFA
