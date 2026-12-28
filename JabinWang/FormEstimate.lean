import JabinWang.FormParticle
import JabinWang.Proposition1Nine

/-!
# A current estimate on every prefix of a closed entropy solution
-/

namespace JabinWang
open MeasureTheory Set Filter Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f k : Cell d → ℝ} {t C σ T : ℝ}
  {κ : KernelDistribution d}

theorem FisherGradient.form_estimate (e : OrthonormalBasis (Fin d) ℝ E)
    (h : FisherGradient ρ w e t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hn : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (ht : 0 ≤ t) (hk : FormBound k C) (hg : Measurable k)
    (hper : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ))) (i : Fin N) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ t
    Integrable (fun z => k (z.2 i)) μ ∧
      (∫ z, |k (z.2 i)| ∂μ) ≤ C * (t + (∫ z, ‖densityScore ρ w i z‖ ^ 2 ∂μ) / 4) := by
  haveI := particleLaw_finite hm hp hn
  have hs := h.torusScore hm hp hn i
  have hb := hs.integrate hk hg hper
  rw [torusScore_cost e hm hp hn ht i hs] at hb
  exact hb

variable {σN : ℝ}

theorem ClosedEntropySolution.fisher_gradient (h : ClosedEntropySolution ρ w e F f κ σN T)
    (he : Orthonormal ℝ e) (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (ht : t ∈ Icc 0 T) : FisherGradient ρ w e t := by
  have hs := h.gradient.slices h.measurable h.nonneg h.mass he
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => (h.finiteAt h0 s hs).fisher)
  exact (h.finiteAt h0 t ht).fisher.gradient ht h.measurable h.nonneg h.mass he hs

/-- The observed function may differ from the driving field. The only
dependence on the latter is through its divergence in the Fisher budget. -/
theorem ClosedEntropySolution.form_estimate (e : OrthonormalBasis (Fin d) ℝ E)
    (h : ClosedEntropySolution ρ w e F f κ σN T) (hN : 0 < N)
    (hσ : 0 < σ) (hle : σ ≤ σN) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) (ht : t ∈ Icc 0 T)
    (hb : FormBound k C) (hg : Measurable k)
    (hper : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ))) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    let μ := particleLaw m ρ t
    (∀ i : Fin N, Integrable (fun z => k (z.2 i)) μ) ∧
    (∑ i : Fin N, ∫ z, |k (z.2 i)| ∂μ) / N ≤
      C * (t + fisherBudget N (logPairing m (ρ 0) (ρ 0)) κ f σ t / 4) := by
  intro m μ
  have hi := (h.fisher_gradient e.orthonormal h0 ht).form_estimate e
    h.measurable h.nonneg (fun s hs => h.mass s (Icc_subset_Icc_right ht.2 hs)) ht.1 hb hg hper
  have hs := h.score_bound hN hσ hle e.orthonormal hk hd hF h0 ht
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun i => (hi i).1,?_⟩
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun i _ => (hi i).2) hn.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 4))) hb.nonneg)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_div,scoreEnergy]
  exact le_of_eq (by field_simp)

end JabinWang
