import JabinWang.LawRelative
import JabinWang.InteractionTime

/-!
# Disintegration of the uncentered drift

Each scalar action in the weak particle equation is integrable over
the time interval. Fubini gives the integrated drift as the integral
of the fixed-time actions, including the matrix potential term.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {s : ℝ}

/-- An integrable observable under the particle law has an integrable
average under the fixed-time laws. -/
theorem intervalIntegrable_particleSlice (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x) (hs : 0 ≤ s) {g : ℝ × (Fin N → Cell d) → ℝ}
    (hi : Integrable g (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    IntervalIntegrable (fun q => ∫ z, g z ∂particleSlice ρ q) volume 0 s := by
  simpa only [fun q => integral_particleSlice hm.of_uncurry_left (hp q) g] using
    (particleLaw_integral hs hm hp hi).2

private def SliceIdentity (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ)
    (A : Measure (ℝ × (Fin N → Cell d)) → ℝ) : Prop :=
  IntervalIntegrable (fun q => A (particleSlice ρ q)) volume 0 s ∧
  A (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) =
    ∫ q in (0 : ℝ)..s, A (particleSlice ρ q)

private theorem slice_integral (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x) (hs : 0 ≤ s) {g : ℝ × (Fin N → Cell d) → ℝ}
    (hi : Integrable g (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    SliceIdentity ρ s (fun μ => ∫ z, g z ∂μ) := by
  refine ⟨intervalIntegrable_particleSlice hm hp hs hi, ?_⟩
  rw [intervalIntegral.integral_of_le hs]
  exact integral_particleLaw_slices hm hp hi

variable {A B : Measure (ℝ × (Fin N → Cell d)) → ℝ}

private theorem SliceIdentity.add (ha : SliceIdentity ρ s A) (hb : SliceIdentity ρ s B) :
    SliceIdentity ρ s (fun μ => A μ + B μ) := by
  refine ⟨ha.1.add hb.1, ?_⟩
  dsimp only
  rw [intervalIntegral.integral_add ha.1 hb.1, ha.2, hb.2]

private theorem SliceIdentity.sub (ha : SliceIdentity ρ s A) (hb : SliceIdentity ρ s B) :
    SliceIdentity ρ s (fun μ => A μ - B μ) := by
  refine ⟨ha.1.sub hb.1, ?_⟩
  dsimp only
  rw [intervalIntegral.integral_sub ha.1 hb.1, ha.2, hb.2]

private theorem SliceIdentity.sum {ι : Type*} [Fintype ι]
    {G : ι → Measure (ℝ × (Fin N → Cell d)) → ℝ}
    (h : ∀ i, SliceIdentity ρ s (G i)) : SliceIdentity ρ s (fun μ => ∑ i, G i μ) := by
  have hi (i : ι) (_ : i ∈ univ) :
      IntervalIntegrable (fun q => G i (particleSlice ρ q)) volume 0 s := (h i).1
  constructor
  · have he : (fun q => ∑ i, G i (particleSlice ρ q)) = ∑ i, fun q => G i (particleSlice ρ q) := by
      funext q
      rw [sum_apply]
    rw [he]
    exact IntervalIntegrable.sum univ hi
  · rw [intervalIntegral.integral_finset_sum hi]
    exact sum_congr rfl fun i _ => (h i).2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K : ℝ} {F : Cell d → E} {e : Fin d → E}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {T : TestData (Fin N → Cell d) E N}

private theorem drift_identity (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x) (hk : KernelSplit κ W U K)
    (hs : 0 ≤ s) [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]
    (hF : ∀ i : Fin N, Integrable (fun z => F (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hT : RelativeTestData (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u e T) :
    SliceIdentity ρ s (fun μ => uncenteredDrift μ F W U e u T) := by
  let H := weightedTestDerivative e u T.grad ((torusTests N e).hessian T)
  let a := fun (i : Fin N) z => ⟪F (z.2 i), T.grad i z⟫
  let b := fun i j z => ⟪T.grad i z, e j⟫ * particleRow (U j) i z
  let c := fun i k z => H i k z * particleRow
    (W (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) i z
  have ha (i : Fin N) : SliceIdentity ρ s (fun μ => ∫ z, a i z ∂μ) :=
    slice_integral hm hp hs (integrable_inner_of_top (hF i) (hT.1 i))
  have hb (i : Fin N) (j : Fin d) : SliceIdentity ρ s (fun μ => ∫ z, b i j z ∂μ) :=
    slice_integral hm hp hs
      ((((hT.1 i).inner_const (𝕜 := ℝ) (e j)).integrable le_top).mul_of_top_left
        (particleRow_memLp (hk.vector_meas j) (hk.vector_bound j) i))
  have hc (i : Fin N) (k : Fin (d * d)) : SliceIdentity ρ s (fun μ => ∫ z, c i k z ∂μ) :=
    slice_integral hm hp hs ((hT.2.1 i k).mul_of_top_left
      (particleRow_memLp (hk.matrix_meas _ _) (hk.matrix_bound _ _) i))
  exact SliceIdentity.sum (G := fun i μ => (∫ z, a i z ∂μ) +
      (∑ j, ∫ z, b i j z ∂μ) - ∑ k, ∫ z, c i k z ∂μ)
    fun i => ((ha i).add (SliceIdentity.sum (G := fun j μ => ∫ z, b i j z ∂μ) (hb i))).sub
      (SliceIdentity.sum (G := fun k μ => ∫ z, c i k z ∂μ) (hc i))

/-- The uncentered action on time slices is integrable up to the
endpoint of the particle law. -/
theorem intervalIntegrable_uncenteredDrift (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x) (hk : KernelSplit κ W U K)
    (hs : 0 ≤ s) [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]
    (hF : ∀ i : Fin N, Integrable (fun z => F (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hT : RelativeTestData (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u e T) :
    IntervalIntegrable (fun q => uncenteredDrift (particleSlice ρ q) F W U e u T) volume 0 s :=
  (drift_identity hm hp hk hs hF hT).1

/-- Disintegrate the full drift, using the same weighted test derivative
at each time as in the integrated equation. -/
theorem uncenteredDrift_slices (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x) (hk : KernelSplit κ W U K)
    (hs : 0 ≤ s) [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]
    (hF : ∀ i : Fin N, Integrable (fun z => F (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hT : RelativeTestData (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u e T) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    uncenteredDrift (particleLaw m ρ s) F W U e u T =
      ∫ q in (0 : ℝ)..s, uncenteredDrift (particleSlice ρ q) F W U e u T :=
  (drift_identity hm hp hk hs hF hT).2

end JabinWang
