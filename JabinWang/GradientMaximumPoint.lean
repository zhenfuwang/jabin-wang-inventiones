import JabinWang.GradientUniform
import JabinWang.VectorGradient
import JabinWang.AlmostEverywhereTime

/-!
# The essential gradient bound is a true maximum on the closed slab
-/

namespace JabinWang

open MeasureTheory Filter Set SobolevTrace
open scoped ENNReal Topology RealInnerProductSpace

namespace ContinuousGradient

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {j : Fin d}

variable {G : ℝ}

theorem length_continuous (hv : TraceReference v T c) (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc 0 T, Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M) :
    ContinuousOn (fun z : ℝ × Cell d => vectorLength (canonicalGrad v z.1) z.2)
      (Icc 0 T ×ˢ univ) := by
  unfold vectorLength
  exact (continuousOn_finset_sum _ fun i _ => (joint hv hM h i).pow 2).sqrt

theorem length_periodic (h : Bounds v s p M) (b : Fin d → ℤ) :
    Function.Periodic (vectorLength (canonicalGrad v s)) (fun j => (b j : ℝ)) := by
  intro x
  simp only [vectorLength, fun i => (h.gradient i).periodic b x]

private theorem spatial {f : ℝ × Cell d → ℝ} (hc : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hs : s ∈ Icc 0 T) : Continuous (fun x => f (s,x)) := by
  have he : Continuous (fun x : Cell d => (s,x)) := continuous_const.prodMk continuous_id
  exact hc.comp_continuous he (fun _ => ⟨hs,trivial⟩)

private theorem temporal {f : ℝ × Cell d → ℝ} (hc : ContinuousOn f (Icc 0 T ×ˢ univ))
    (x : Cell d) : ContinuousOn (fun s => f (s,x)) (Icc 0 T) := by
  have he : ContinuousOn (fun t : ℝ => (t,x)) (Icc 0 T) :=
    continuousOn_id.prodMk continuousOn_const
  exact hc.comp he (fun _ hu => ⟨hu,trivial⟩)

/-- A continuous periodic representative upgrades the almost everywhere
spatial bound first. The time bound then follows by one-sided continuity. -/
theorem length_le_iff (hv : TraceReference v T c) (hT : 0 < T) (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc 0 T, Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M) (hG : 0 ≤ G) :
    gradientMaximum v T ≤ ENNReal.ofReal G ↔
      ∀ s ∈ Icc 0 T, ∀ x, vectorLength (canonicalGrad v s) x ≤ G := by
  rw [gradientMaximum_le_iff hG hv.joint]
  have hc := length_continuous hv hM h
  constructor
  · intro he s hs x
    have ht : ∀ᵐ t ∂volume.restrict (Icc 0 T), vectorLength (canonicalGrad v t) x ≤ G := by
      filter_upwards [he, ae_restrict_mem measurableSet_Icc] with t ht hmem
      let f := vectorLength (canonicalGrad v t)
      have hf : Continuous f := spatial hc hmem
      have ha : ∀ᵐ y ∂volume, f y ≤ G := by
        apply periodic_ae_of_cell (p := fun a => a ≤ G) (length_periodic (h t hmem))
        filter_upwards [ht.bound] with y hy
        exact le_of_sq_le_sq (by rwa [vectorLength_sq]) hG
      have heq : (fun y => max (f y) G) = fun _ => G :=
        (Continuous.ae_eq_iff_eq volume (hf.max continuous_const) continuous_const).mp
          (ha.mono fun _ hy => max_eq_right hy)
      exact (le_max_left (f x) G).trans_eq (congrFun heq x)
    have hcx := temporal hc x
    exact le_of_ae_le_Icc hT hcx.lowerSemicontinuousOn continuousOn_const ht s hs
  · intro he
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    refine ⟨hG, ae_of_all _ fun x => ?_⟩
    rw [← vectorLength_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (he s hs x) 2

end ContinuousGradient

end JabinWang
