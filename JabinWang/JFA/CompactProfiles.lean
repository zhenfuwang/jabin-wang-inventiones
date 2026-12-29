import JabinWang.JFA.TightLimit

/-!
# Compactness of spatial profiles, including periodic representatives
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology

variable {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [IsLocallyFiniteMeasure m]
    {W : Y → Y} {L A : ℝ} {p q : Y → ℝ} {u : I → Y → ℝ}
    {l : Filter I} {B : Boundary Y}

/-- Reduction to one cell determines continuous representatives on the cover. -/
def Determines (m : Measure Y) (W : Y → Y) :=
  ∀ p q : Y → ℝ, Continuous p → Continuous q → (∀ y, p (W y) = p y) →
    (∀ y, q (W y) = q y) → p =ᵐ[m] q → p = q

structure Regular (m : Measure Y) (W : Y → Y) (L A : ℝ) (p : Y → ℝ) : Prop extends Density m p where
  positive : 0 ≤ L
  lip : ∀ x y, dist (p x) (p y) ≤ L * dist x y
  bounded : ∀ x, p x ≤ A
  invariant : ∀ x, p (W x) = p x

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y] [IsLocallyFiniteMeasure m] in
theorem Regular.continuous (h : Regular m W L A p) : Continuous p :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L,h.positive⟩) h.lip).continuous

structure StrongLimit (m : Measure Y) (u : I → Y → ℝ) (l : Filter I) (p : Y → ℝ) : Prop where
  pointwise : ∀ x, Tendsto (fun i => u i x) l (𝓝 (p x))
  compact : ∀ K : Set Y, IsCompact K → TendstoUniformlyOn u p l K
  norm : Tendsto (fun i => variation m (u i) p) l (𝓝 0)

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y] [IsLocallyFiniteMeasure m] in
theorem StrongLimit.weak (h : StrongLimit m u l p) (hu : ∀ i, Density m (u i)) (hp : Density m p) :
    Weak m l u p := variation_weak (fun i => (hu i).integrable) hp.integrable h.norm

theorem regular_compact (U : Ultrafilter I) (hu : ∀ i, Regular m W L A (u i))
    (ht : NoEscape m u) :
    ∃ p, Regular m W L A p ∧ StrongLimit m u (U : Filter I) p := by
  have hl (x) : ∃ y ∈ Icc 0 A, Tendsto (fun i => u i x) (U : Filter I) (𝓝 y) :=
    isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => u i x)
      (show ∀ᶠ i in (U : Filter I), u i x ∈ Icc 0 A from Eventually.of_forall
        fun i => ⟨(hu i).nonneg x,(hu i).bounded x⟩)
  choose p hp h using hl
  have hL : 0 ≤ L := (Eventually.of_forall (f := (U : Filter I)) fun i => (hu i).positive).exists.choose_spec
  have hd (x y) : dist (p x) (p y) ≤ L * dist x y := le_of_tendsto'
    ((h x).dist (h y)) (fun i => (hu i).lip x y)
  have hc := (LipschitzWith.of_dist_le_mul (K := ⟨L,hL⟩) hd).continuous
  have hloc : ∀ K : Set Y, IsCompact K → TendstoUniformlyOn u p (U : Filter I) K :=
    fun _ hk => uniform_lip hL (fun i => (hu i).lip) hd h hk
  obtain ⟨hq,hv⟩ := tight_variation (fun i => (hu i).toDensity) ht hc (fun x => (hp x).1) hloc
  refine ⟨p,⟨hq,hL,hd,fun x => (hp x).2,fun x => ?_⟩,h,hloc,hv⟩
  exact tendsto_nhds_unique (h (W x)) ((h x).congr' (Eventually.of_forall fun i => (hu i).invariant x |>.symm))

theorem regular_identify (U : Ultrafilter I) (hi : B.Interior m) (hw : Determines m W)
    (hu : ∀ i, Regular m W L A (u i)) (ht : NoEscape m u)
    (hp : Regular m W L A p)
    (h : ∀ φ, Static B φ → Tendsto (fun i => observe m (u i) φ) (U : Filter I)
      (𝓝 (observe m p φ))) : StrongLimit m u (U : Filter I) p := by
  obtain ⟨q,hq,hv⟩ := regular_compact U hu ht
  have he := hv.weak (fun i => (hu i).toDensity) hq.toDensity
  have eq := trace_unique hi hp.toDensity hq.toDensity
    (fun φ hφ => tendsto_nhds_unique (h φ hφ) (he _ hφ.top))
  rw [hw p q hp.continuous hq.continuous hp.invariant hq.invariant eq]
  exact hv


end
end JabinWang.JFA.Split
