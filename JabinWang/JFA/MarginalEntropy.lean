import JabinWang.JFA.Empirical

/-!
# Relative entropy of the kinetic marginals

The comparison works on a noncompact phase space and allows vacuum in
the one-particle density. The exact coefficient one holds for every
selection of labels under exchangeability, or on average for a uniform
cover without any symmetry.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SigmaFinite m]
  {N k : ℕ} {p : (Fin N → Z) → ℝ} {q : Z → ℝ}

theorem marginal_kl_likelihood (hq : Density m q)
    (h : DominatedDensities (iid m N) p (productDensity N q)) (a : Fin k ↪ Fin N) :
    particleKL m (marginalDensity m a p) q =
      particleKL (lawOfDensity m q)
        (marginalDensity (lawOfDensity m q) a (likelihood p q)) (fun _ => 1) := by
  haveI := hq.probability
  let r := marginalDensity (lawOfDensity m q) a (likelihood p q)
  have hr : Measurable r := measurable_marginalDensity _ a (h.left.div h.right)
  have he : lawOfDensity (iid m k) (marginalDensity m a p) =
      lawOfDensity (iid (lawOfDensity m q) k) r := by
    rw [← hq.tensor_law, lawOfDensity, lawOfDensity, lawOfDensity,
      ← withDensity_mul _ (hq.tensor k).measurable.ennreal_ofReal hr.ennreal_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [marginal_likelihood hq h a] with y hy
    rw [hy,ENNReal.ofReal_mul ((hq.tensor k).nonneg y)]
    rfl
  have h1 : productDensity k (fun _ : Z => (1 : ℝ)) = fun _ => 1 := by
    funext z
    simp [productDensity]
  have hv : lawOfDensity (iid (lawOfDensity m q) k) (productDensity k (fun _ => 1)) =
      iid (lawOfDensity m q) k := by simp [h1, lawOfDensity]
  change InformationTheory.klDiv (lawOfDensity (iid m k) (marginalDensity m a p))
    (lawOfDensity (iid m k) (productDensity k q)) / k =
    InformationTheory.klDiv (lawOfDensity (iid (lawOfDensity m q) k) r)
      (lawOfDensity (iid (lawOfDensity m q) k) (productDensity k (fun _ => 1))) / k
  rw [hv,he,hq.tensor_law]

/-- Equation (1.11), interpreted with any ordered list of distinct labels. -/
theorem marginal_entropy (hp : Density (iid m N) p) (hq : Density m q)
    (he : ExchangeableDensity m p) (hk : 0 < k) (a : Fin k ↪ Fin N) :
    particleKL m (marginalDensity m a p) q ≤ particleKL m p q := by
  by_cases hf : particleKL m p q = ∞
  · simp [hf]
  haveI := hq.probability
  have h := dominated_of_particleKL hp hq hf
  have ha := h.ratio_nonneg
  have hb := h.ratio_mass
  rw [hq.tensor_law] at ha hb
  rw [marginal_kl_likelihood hq h,likelihood_kl hq h]
  exact (likelihood_exchangeable hq he).marginalKL_le hk a ha hb
    (h.left.div h.right) (fun _ => one_pos) measurable_const (by simp)

theorem cover_entropy {ι : Type*} [Fintype ι] {A : ι → Fin k ↪ Fin N} {b : ℕ}
    (hp : Density (iid m N) p) (hq : Density m q) (ha : LabelCover A b)
    (hb : 0 < b) (hn : 0 < N) (hk : 0 < k) :
    (∑ i, particleKL m (marginalDensity m (A i) p) q) / Fintype.card ι ≤ particleKL m p q := by
  by_cases hf : particleKL m p q = ∞
  · simp [hf]
  haveI := hq.probability
  have h := dominated_of_particleKL hp hq hf
  have hx := h.ratio_nonneg
  have hy := h.ratio_mass
  rw [hq.tensor_law] at hx hy
  simp_rw [marginal_kl_likelihood hq h,likelihood_kl hq h]
  exact ha.average_KL hb hn hk hx hy (h.left.div h.right)
    (fun _ => one_pos) measurable_const (by simp)

theorem mean_marginal_entropy (hp : Density (iid m N) p) (hq : Density m q)
    (hk : 0 < k) (hle : k ≤ N) :
    (∑ a : Fin k ↪ Fin N, particleKL m (marginalDensity m a p) q) /
      Fintype.card (Fin k ↪ Fin N) ≤ particleKL m p q := by
  obtain ⟨_,hm,hA⟩ := ordered_cover hk hle
  exact cover_entropy hp hq hA hm (hk.trans_le hle) hk

/-- A single limit controls all orders, including orders growing with N.
Normalization is per observed particle. -/
theorem Chaos.marginal_entropy_limit {T : ℝ} {P : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ}
    {Q : ℝ → Z → ℝ} (h : Chaos m P Q T)
    (hp : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 T, Density (iid m N) (P N t))
    (hq : ∀ t ∈ Icc 0 T, Density m (Q t))
    (he : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 T, ExchangeableDensity m (P N t)) :
    Tendsto (fun N => ⨆ t ∈ Icc 0 T, ⨆ k : ℕ, ⨆ _ : 0 < k, ⨆ a : Fin k ↪ Fin N,
      particleKL m (marginalDensity m a (P N t)) (Q t)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.relative
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hp,he] with N hN hE
  refine iSup₂_le fun t ht => iSup_le fun k => iSup_le fun hk => iSup_le fun a => ?_
  exact (marginal_entropy (hN t ht) (hq t ht) (hE t ht) hk a).trans
    (le_iSup₂_of_le t ht le_rfl)

end
end JabinWang.JFA
