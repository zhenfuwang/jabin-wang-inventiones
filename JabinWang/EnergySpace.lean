import JabinWang.EnergyUniform

/-!
# From the squared distance to uniform spatial control on the full cover
-/

namespace JabinWang
open MeasureTheory Filter Real
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

variable {d : ℕ} {s t T σ τ c b B C M L R S B' C' : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {K : Fin d → Cell d → ℝ} {f D : Cell d → ℝ}
  {p q a z : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}
  {h : ℕ → ℝ}
  {r v : ℝ → Cell d → ℝ}
  {A ε X : ℝ} {ν : ℕ → ℝ} {u : ℕ → ℝ → Cell d → ℝ} {w : ℕ → ℝ × Cell d → ℝ}

private theorem cube {δ : ℝ} (hδ : δ ∈ Ioc 0 1) :
    (torusVolume d).real (Set.univ.pi fun _ => Ico 0 δ) = δ ^ d := by
  have hs : (Set.univ.pi fun _ : Fin d => Ico 0 δ) ⊆
      Set.univ.pi (fun _ => Ico (0 : ℝ) 1) :=
    fun _ hx i hi => Set.Ico_subset_Ico le_rfl hδ.2 (hx i hi)
  rw [Measure.real,torusVolume,Measure.restrict_apply
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico),Set.inter_eq_self_of_subset_left hs,
    Real.volume_pi_Ico,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  simp [ENNReal.toReal_ofReal hδ.1.le]

theorem local_bound (hp : SelectedDensity r p T c B C) (hq : SelectedDensity v q T b B' C')
    (hC : 0 ≤ C) (hC' : 0 ≤ C') {δ : ℝ} (hδ : δ ∈ Ioc 0 1) (t : ℝ) (x : Cell d)
    (hε : 0 ≤ ε) (he : ε + (C + C') * δ ≤ dist (p (t,x)) (q (t,x))) :
    δ ^ d * ε^2 ≤ energy p q t := by
  let S := Set.univ.pi (fun _ : Fin d => Ico (0:ℝ) δ)
  have hm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  let g := fun y => (p (t,y) - q (t,y))^2
  have hper : ∀ a : Fin d → ℤ, Function.Periodic g (fun j => (a j : ℝ)) := by
    intro a y
    unfold g
    exact congrArg (fun z : ℝ => z^2) (congrArg₂ (· - ·) (hp.periodic t a y) (hq.periodic t a y))
  have hi : Integrable (fun y => g (y+x)) (torusVolume d) := by
    refine Integrable.of_bound (by unfold g; have := hp.continuous; have := hq.continuous; fun_prop)
      ((B+B')^2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (((norm_sub_le _ _).trans
      (add_le_add (hp.bounded _) (hq.bounded _))).trans (le_abs_self _))
  have hi' : Integrable (S.indicator (fun _ => ε^2)) (torusVolume d) :=
    (integrable_const _).indicator hm
  change _ ≤ ∫ y, g y ∂torusVolume d
  rw [← integral_cell_shift hper x]
  have hi'' : δ ^ d * ε^2 = ∫ y, S.indicator (fun _ => ε^2) y ∂torusVolume d := by
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,← cube hδ]
  rw [hi'']
  refine integral_mono hi' hi fun y => ?_
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]
    have hd : dist (y+x) x ≤ δ := by
      rw [dist_eq_norm,add_sub_cancel_right]
      refine (pi_norm_le_iff_of_nonneg hδ.1.le).mpr fun j => ?_
      rw [Real.norm_of_nonneg (hy j trivial).1]
      exact (hy j trivial).2.le
    have h₁ := (hp.spatial t x (y+x)).trans (mul_le_mul_of_nonneg_left
      ((dist_comm _ _).le.trans hd) hC)
    have h₂ := (hq.spatial t (y+x) x).trans (mul_le_mul_of_nonneg_left hd hC')
    have h₃ := he.trans (dist_triangle4 _ (p (t,y+x)) (q (t,y+x)) _)
    have h : ε ≤ dist (p (t,y+x)) (q (t,y+x)) := by linarith only [h₁,h₂,h₃]
    rw [Real.dist_eq] at h
    exact sq_le_sq.mpr ((abs_of_nonneg hε).le.trans h)
  · rw [Set.indicator_of_notMem hy]
    exact sq_nonneg _

theorem pointwise_bound (hp : SelectedDensity r p T c B C) (hq : SelectedDensity v q T b B' C')
    (hC : 0 ≤ C) (hC' : 0 ≤ C') {δ : ℝ} (hδ : δ ∈ Ioc 0 1) (t : ℝ) (x : Cell d) :
    dist (p (t,x)) (q (t,x)) ≤ (C+C') * δ + √(energy p q t / δ^d) := by
  rw [add_comm,← sub_le_iff_le_add]
  rcases le_total (dist (p (t,x)) (q (t,x)) - (C+C')*δ) 0 with hl | hl
  · exact hl.trans (sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  have hδ' := hδ.1
  rw [le_div_iff₀' (by positivity : 0 < δ ^ d)]
  exact local_bound hp hq hC hC' hδ t x hl (sub_add_cancel _ _).le

/-- The constants in the pointwise estimate are independent of the point.
Consequently uniform control in time of the integrated squared error suffices. -/
theorem uniform_spatial (hp : ∀ n, SelectedDensity (u n) (w n) T c B C)
    (hq : SelectedDensity v q T b B' C') (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (he : TendstoUniformlyOn (fun n => energy (w n) q) (fun _ => 0) atTop (Icc 0 T)) :
    TendstoUniformlyOn w q atTop (Icc 0 T ×ˢ Set.univ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let δ := min 1 (ε / 2 / (C + C' + 1))
  have hδ : δ ∈ Ioc 0 1 := ⟨by unfold δ; positivity, min_le_left _ _⟩
  have hδ' := hδ.1
  have h₁ : (C + C') * δ ≤ ε/2 := by
    have hk : 0 < C + C' + 1 := by positivity
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.1.le).trans
      ((le_div_iff₀' hk).mp (min_le_right _ _))
  have hh : 0 < δ ^ d * (ε/2)^2 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp he _ hh] with n hn
  rintro ⟨t,x⟩ ht
  have hi := hn t ht.1
  rw [dist_zero_left,Real.norm_of_nonneg (show 0 ≤ energy (w n) q t from squareGap_nonneg _ _ _)]
    at hi
  rw [dist_comm]
  by_contra! hlo
  have h₂ : ε/2 + (C+C')*δ ≤ dist (w n (t,x)) (q (t,x)) :=
    le_trans (by linarith only [h₁] : ε/2 + (C+C')*δ ≤ ε) hlo
  exact hi.not_ge (local_bound (hp n) hq hC hC' hδ t x (half_pos hε).le h₂)

theorem uniform_density (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hn : ∀ n, 0 ≤ ν n)
    (hc : ∀ n, Comparison (u n) v (w n) q T c b B C B' C' A (ν n) σ)
    (hν : Tendsto ν atTop (𝓝 σ))
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (u n 0) (v 0)) atTop (𝓝 0)) :
    TendstoUniformlyOn w q atTop (Icc 0 T ×ˢ Set.univ) :=
  uniform_spatial (fun n => (hc n).left) (hc 0).right (hc 0).first (hc 0).second
    (uniform_energy hA hσ hn hc hν h₀)

end FlowEnergy

end JabinWang
