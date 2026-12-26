import JabinWang.RelativeTime
import JabinWang.UncenteredSolution

/-!
# Relative-coordinate tests under the particle law

The spatial gradient and finite Fisher information yield a common set
of good time slices for every test. On an initial time interval we first
check integrability of the weights, then integrate the slice identities.
No drift or entropy inequality enters this argument.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bounds and relative-coordinate testing for the weighted gradient
of a particle test. -/
def RelativeTestData (μ : Measure (ℝ × (Fin N → Cell d)))
    (u : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (T : TestData (Fin N → Cell d) E N) : Prop :=
  (∀ i, MemLp (T.grad i) ⊤ μ) ∧
  (∀ i k, Integrable (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k) μ) ∧
  ∀ i l, i ≠ l → ∀ k, RelativeCoordinate μ i l (finProdFinEquiv.symm k).2
    (fun z => ⟪T.grad i z, e (finProdFinEquiv.symm k).1⟫)
    (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k)

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {t : ℝ}

/-- At almost every time, the slice law permits all configuration and
one-particle tests, with a common exceptional set. -/
theorem relativeTests_particleSlice (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (he : Orthonormal ℝ e)
    (hfisher : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s)
    (hgradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ T,
      (∃ φ, JointPeriodicTest φ ∧ T = configurationTest e φ) ∨
        (torusTests N e).admissible T →
      RelativeTestData (particleSlice ρ s) (densityScore ρ w) e T := by
  have hf := fisherGradient_of_joint hm hp hmass he hfisher hgradient
  filter_upwards [jointScore_particleSlice hm hp hf hgradient,
    densityScore_particleSlice hm hp hf, ae_restrict_mem measurableSet_Icc] with s hj hu hst
  haveI := particleSlice_finite (hp s) (hmass s hst)
  exact fun _ hT => hj.relativeTests hu he (particleSlice_time ρ s) hT

private theorem test_integrability {μ : Measure (ℝ × (Fin N → Cell d))} [IsFiniteMeasure μ]
    {u : Fin N → ℝ × (Fin N → Cell d) → E}
    (hu : ∀ i, MemLp (u i) 2 μ) (hw : CoordinateScore μ u e)
    (he : Orthonormal ℝ e) (ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t)
    {T : TestData (Fin N → Cell d) E N}
    (hT : (∃ φ, JointPeriodicTest φ ∧ T = configurationTest e φ) ∨
      (torusTests N e).admissible T) :
    (∀ i, MemLp (T.grad i) ⊤ μ) ∧
    ∀ i k, Integrable (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k) μ := by
  rcases hT with ⟨φ, hφ, rfl⟩ | hT
  · have hv (i : Fin N) : MemLp ((configurationTest e φ).grad i) ⊤ μ :=
      sum_memLp_top (g := fun j z => jointPartial i j φ z.2)
        (fun j => joint_memLp_top (partial_joint hφ i j))
    refine ⟨hv, fun i k => ?_⟩
    let j := finProdFinEquiv.symm k
    have ha := ((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j.2)
    have hb := (hv i).inner_const (𝕜 := ℝ) (e j.1)
    unfold weightedTestDerivative
    simp only [configuration_hessian he hφ]
    exact (ha.mul_of_top_left hb).add
      ((joint_memLp_top (partial_joint (partial_joint hφ i j.1) i j.2)).integrable le_top)
  · obtain ⟨hv, hH, _⟩ := hw.weightedTests hu he ht hT
    exact ⟨hv, hH⟩

/-- The score and the two weighted test families give relative-coordinate
identities on almost every initial interval. -/
theorem relativeTests_particleLaw (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (he : Orthonormal ℝ e)
    (hfisher : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s)
    (hgradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
      (∀ i, MemLp (densityScore ρ w i) 2 μ) ∧
      (∀ i l, i ≠ l → ∀ j, RelativeCoordinate μ i l j (fun _ => 1)
        (fun z => ⟪densityScore ρ w i z, e j⟫)) ∧
      ∀ T, (∃ φ, JointPeriodicTest φ ∧ T = configurationTest e φ) ∨
          (torusTests N e).admissible T →
        RelativeTestData μ (densityScore ρ w) e T := by
  have hf := fisherGradient_of_joint hm hp hmass he hfisher hgradient
  have hj := jointScore_particleSlice hm hp hf hgradient
  have hslices := relativeTests_particleSlice hm hp hmass he hfisher hgradient
  filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with s hs hst
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  haveI : IsFiniteMeasure (particleLaw m ρ s) := particleLaw_finite hm hp
    (fun q hq => hmass q (Icc_subset_Icc_right hst.2 hq))
  obtain ⟨hu, hw⟩ := hs.score hm hp
  refine ⟨hu, fun i l hil j => ?_, fun T hT => ?_⟩
  · exact relativeCoordinate_time hm hp hst (integrable_const _)
      (((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j))
      (hj.mono fun _ h => h.relative i l hil j)
  · obtain ⟨hv, hH⟩ := test_integrability hu hw he (particleLaw_time m ρ s) hT
    refine ⟨hv, hH, fun i l hil k => ?_⟩
    exact relativeCoordinate_time hm hp hst
      (((hv i).integrable le_top).inner_const (𝕜 := ℝ) (e (finProdFinEquiv.symm k).1))
      (hH i k) (hslices.mono fun _ h => (h T hT).2.2 i l hil k)

end JabinWang
