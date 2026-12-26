import JabinWang.JointLimit

/-!
# Uniqueness of the joint representative

At each time in a nondegenerate closed interval the essential limit
filter is nontrivial. Uniqueness of the test limits identifies the full
particle law, even at a time where the original density was changed.
-/

namespace JabinWang
open MeasureTheory Set

/-- Any two representatives obtained from the same essential limits agree
almost everywhere in space at each fixed time. -/
theorem JointLimit.unique {N d : ℕ} {ρ q q' : ℝ → (Fin N → Cell d) → ℝ} {t : ℝ}
    (h : JointLimit ρ q t) (h' : JointLimit ρ q' t) (ht : 0 < t) :
    ∀ s ∈ Icc 0 t, q s =ᵐ[Measure.pi (fun _ => torusVolume d)] q' s := by
  intro s hs
  haveI := traceFilter_neBot ht hs
  refine eq_of_joint_tests ⟨h.measurable.of_uncurry_left, h.nonneg s, h.mass s hs⟩
    ⟨h'.measurable.of_uncurry_left, h'.nonneg s, h'.mass s hs⟩ ?_
  intro φ hφ
  exact tendsto_nhds_unique (h.limit s hs φ hφ.1.continuous.measurable hφ.2.2)
    (h'.limit s hs φ hφ.1.continuous.measurable hφ.2.2)

end JabinWang
