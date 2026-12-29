import JabinWang.JFA.CompactProfiles

/-!
# Strong convergence for moving time samples

Lipschitz control of spatial profiles converts time continuity on
the interior tests into joint continuity on the covering space.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology

variable {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [IsLocallyFiniteMeasure m]
    {W : Y → Y} {L A T : ℝ} {p : Y → ℝ} {q : ℝ → Y → ℝ} {u : ℕ → ℝ → Y → ℝ}
    {B : Boundary Y}

structure RegularFamily (m : Measure Y) (W : Y → Y) (L A : ℝ)
    (u : ℕ → ℝ → Y → ℝ) (T : ℝ) : Prop where
  regular : ∀ n t, t ∈ Icc 0 T → Regular m W L A (u n t)
  tight : Tight m u T

structure RegularTrace (m : Measure Y) (B : Boundary Y) (W : Y → Y)
    (L A : ℝ) (q : ℝ → Y → ℝ) : Prop where
  regular : ∀ t, Regular m W L A (q t)
  tight : NoEscape m q
  test : ∀ φ, Static B φ → Continuous (fun t => observe m (q t) φ)

namespace RegularTrace
variable (h : RegularTrace m B W L A q) (hi : B.Interior m) (hw : Determines m W)
include h hi hw

theorem moving (U : Ultrafilter I) {s : I → ℝ} {t : ℝ} (hs : Tendsto s (U : Filter I) (𝓝 t)) :
    StrongLimit m (fun i => q (s i)) (U : Filter I) (q t) := by
  apply regular_identify U hi hw (fun i => h.regular (s i)) _ (h.regular t)
  · exact fun φ hφ => ((h.test φ hφ).tendsto t).comp hs
  intro ε hε
  obtain ⟨K,hK,hb⟩ := h.tight ε hε
  exact ⟨K,hK,fun i => hb (s i)⟩

theorem joint : Continuous (Function.uncurry q) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hU
  have ht := h.moving hi hw U ((continuous_fst.tendsto z).mono_left hU)
  apply (ht.pointwise z.2).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun w => (h.regular w.1).lip z.2 w.2) ?_
  simpa using ((tendsto_const_nhds (x := z.2)).dist
    ((continuous_snd.tendsto z).mono_left hU)).const_mul L

theorem weak (T : ℝ) : weakContinuous m q T := by
  intro f hf
  apply Continuous.continuousOn
  rw [continuous_iff_continuousAt]
  intro t
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hU
  exact (h.moving hi hw U (show Tendsto id (U : Filter ℝ) (𝓝 t) from hU)).weak
    (fun i => (h.regular i).toDensity) (h.regular t).toDensity f hf

end RegularTrace

def UniformVariation (m : Measure Y) (u : ℕ → ℝ → Y → ℝ) (q : ℝ → Y → ℝ) (T : ℝ) :=
  TendstoUniformlyOn (fun n t => variation m (u n t) (q t)) (fun _ => 0)
    (refinement : Filter ℕ) (Icc 0 T)

theorem RegularFamily.moving (h : RegularFamily m W L A u T) (hi : B.Interior m)
    (hw : Determines m W) (hq : RegularTrace m B W L A q)
    {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc 0 T) {t : ℝ}
    (ht : ∀ φ, Static B φ → Tendsto (fun n => observe m (u n (s n)) φ)
      (refinement : Filter ℕ) (𝓝 (observe m (q t) φ))) :
    StrongLimit m (fun n => u n (s n)) (refinement : Filter ℕ) (q t) := by
  refine regular_identify refinement hi hw (fun n => h.regular n _ (hs n)) ?_ (hq.regular t) ht
  intro ε hε
  obtain ⟨K,hK,hb⟩ := h.tight ε hε
  exact ⟨K,hK,fun i => hb i (s i) (hs i)⟩

theorem RegularFamily.uniform (h : RegularFamily m W L A u T) (hi : B.Interior m)
    (hw : Determines m W) (hq : RegularTrace m B W L A q) (hT : 0 ≤ T)
    (he : ∀ s : ℕ → ℝ, (∀ n, s n ∈ Icc 0 T) → ∀ t ∈ Icc 0 T,
      Tendsto s (refinement : Filter ℕ) (𝓝 t) → ∀ φ, Static B φ →
      Tendsto (fun n => observe m (u n (s n)) φ) (refinement : Filter ℕ)
        (𝓝 (observe m (q t) φ))) :
    UniformVariation m u q T ∧ weakUniform m u q T := by
  constructor
  · refine uniform_of_times hT continuousOn_const fun s hs t ht hl => ?_
    have h1 := (h.moving hi hw hq hs (he s hs t ht hl)).norm
    have h2 := (hq.moving hi hw refinement hl).norm
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine squeeze_zero (fun _ => variation_nonneg _ _ _) (fun n => ?_) h3
    rw [variation_symm m (q (s n))]
    exact variation_triangle (h.regular n _ (hs n)).integrable (hq.regular t).integrable
      (hq.regular _).integrable
  intro f hf
  refine uniform_of_times hT (hq.weak hi hw T _ hf) fun s hs t ht hl => ?_
  exact (h.moving hi hw hq hs (he s hs t ht hl)).weak (fun n => (h.regular n _ (hs n)).toDensity)
    (hq.regular _).toDensity f hf


end
end JabinWang.JFA.Split
