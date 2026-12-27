import JabinWang.RelativeEvolution
import JabinWang.RelativeGronwall
import JabinWang.ReferenceUniqueness

/-!
# Comparison of regular solutions with only bounded external divergence
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc)
open scoped ENNReal Topology RealInnerProductSpace

namespace RelativeFlow

variable {d : ℕ} {c b C G τ σ K L : ℝ} {p q f g A B : Cell d → ℝ}
  {P Q V W : Fin d → Cell d → ℝ}
  {κ : KernelDistribution d} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {u v : ℝ → Cell d → ℝ} {t T M : ℝ}
  {a z : ℝ → Cell d → ℝ}

/-- A direct estimate in terms of the two negative norms, with the
exact time integral of the viscosity error. -/
noncomputable def bound (κ : KernelDistribution d) (τ σ b G t : ℝ) (D : ℝ≥0∞) : ℝ≥0∞ :=
  let L := G / b
  let A := growth κ τ L
  ENNReal.ofReal (exp (A * t)) * D +
    ENNReal.ofReal (response A t * (d * viscosityRate σ τ L))

theorem bound_le (κ : KernelDistribution d) (hτ : 0 < τ) (σ : ℝ) (hL : 1 ≤ G / b)
    (ht : 0 ≤ t) (D : ℝ≥0∞) :
    bound κ τ σ b G t D ≤ stabilityBound κ τ σ b G t D := by
  have hg := growth_nonneg κ hτ (zero_le_one.trans hL)
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (growth_le κ hτ hL) ht)
  have hm := viscosityRate_nonneg σ (G / b) hτ
  unfold bound stabilityBound
  dsimp only
  rw [mul_add]
  refine add_le_add (mul_le_mul_right' (ENNReal.ofReal_le_ofReal he) D) ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul ((response_le hg t).trans (mul_le_mul_of_nonneg_right he ht))
    (viscosity_le d σ (G / b) hτ) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem Evolution.ratio (hu : Evolution κ F f e u a τ T c C) (ht : 0 < T) : 1 ≤ C / c := by
  haveI : NeZero (volume.restrict (Icc 0 T)) :=
    ⟨mt Measure.restrict_eq_zero.mp (by
      rw [Real.volume_Icc,sub_zero]
      exact (ENNReal.ofReal_pos.mpr ht).ne')⟩
  obtain ⟨_,_,hp,_⟩ := hu.spatial.exists
  exact hp.ratio_ge_one

theorem Evolution.stability (hu : Evolution κ F f e u a τ T c C)
    (hv : Evolution κ F f e v z σ T b G) (ht : 0 < T) (hτ : 0 < τ)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (t : ℝ) (hst : t ∈ Icc 0 T) :
    densityKL (torusVolume d) (u t) (v t) ≤
      bound κ τ σ b G t (densityKL (torusVolume d) (u 0) (v 0)) := by
  have hb := balance ht hu.trace hv.trace hu.time hv.time hu.integrable hv.integrable
    hu.local_source hv.local_source
  have hK := growth_nonneg κ hτ (zero_le_one.trans (hv.ratio ht))
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (viscosityRate_nonneg σ (G / b) hτ)
  have h := gronwall hb hK (D := d * viscosityRate σ τ (G / b)) (by
    filter_upwards [hu.spatial,hv.spatial] with s hs hs'
    obtain ⟨P,hp,hV,hA⟩ := hs
    obtain ⟨Q,hq,hW,hB⟩ := hs'
    exact slice_estimate hp hq he hk hd hτ hV hW hA hB) hst
  have hf (s) (hs : s ∈ Icc 0 T) := (hu.trace.logDensity hs).finite (hv.trace.logDensity hs)
  have hc := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal (hf t hst), ENNReal.ofReal_add (by positivity)
    (mul_nonneg (response_nonneg hK hst.1) hm), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_toReal (hf 0 (Set.left_mem_Icc.mpr ht.le))] at hc
  exact hc

/-- Compare the representatives chosen by Theorem 1 and record the
relation to the original particle bound. No family of particle laws is
required for this argument. -/
theorem comparison {r s : ℝ → Cell d → ℝ} {I J : Set ℝ}
    (hu : QuadraticTheorem1 r u e F f κ T τ c I)
    (hv : QuadraticTheorem1 s v e F f κ T σ b J) (ht : 0 < T) (hτ : 0 < τ)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hi : referenceExponent d ∈ I)
    (hj : referenceExponent d ∈ J) :
    ∀ t ∈ Icc 0 T,
      let D := densityKL (torusVolume d) (r 0) (s 0)
      densityKL (torusVolume d) (u t) (v t) ≤ bound κ τ σ b (FirstOrder.size s T) t D ∧
      bound κ τ σ b (FirstOrder.size s T) t D ≤ stabilityBound κ τ σ b (FirstOrder.size s T) t D := by
  obtain ⟨a,ha⟩ := of_reference ht he hk hd hF hi hu
  obtain ⟨z,hz⟩ := of_reference ht he hk hd hF hj hv
  intro t hst D
  have h := ha.stability hz ht hτ he hk hd t hst
  rw [hu.toReferenceVersion.initial_distance hv.toReferenceVersion] at h
  exact ⟨h,bound_le κ hτ σ (hz.ratio ht) hst.1 D⟩

end RelativeFlow

end JabinWang
