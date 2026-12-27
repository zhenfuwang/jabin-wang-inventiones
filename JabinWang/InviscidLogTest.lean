import JabinWang.InviscidAverageLimit

/-!
# Logarithmic testing from an integrated reference equation

We mollify the logarithm of a forward average, pass to the limit at
fixed averaging length, then remove that length on a shorter interval.
A countable exhaustion gives the particle inequality on the original
time slab. The endpoint at time zero is unchanged.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter
open scoped Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {σ τ t s c C B R : ℝ} {p b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ}

noncomputable abbrev smoothLogAverage (h : ℝ) (p : ℝ × Cell d → ℝ) :=
  mollifiedTest (fun z => Real.log (timeAverage h p z))

structure LogPairLimit (ρ : ℝ → (Fin N → Cell d) → ℝ) (K : Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) (t : ℝ) : Prop where
  smooth : ∀ s ∈ Ioo 0 t, ∀ h ∈ Ioc (0 : ℝ) 1, s+h ≤ t →
    PairLimit ρ K (fun n => testGradient (smoothLogAverage h p n)) (averageScore h p g) s
  average : ∀ s ∈ Ioo 0 t, PairLimit ρ K (fun n => averageScore (averageScale s t n) p g)
    (quotientGradient p g) s

theorem PairCurrent.log (hk : PairCurrent ρ K t) (hr : RegularDensity p g c B C)
    (hc : 0 < c) : LogPairLimit ρ K p g t := by
  constructor
  · intro s hs h hh _
    have hu := (hr.averaged_test hh.1).log hc (hr.average hh.1).lower
    exact (hk.restrict hs.2.le).limit (hu.gradients s)
  · intro s hs
    obtain ⟨hh, ht⟩ := averageScale_spec hs.2
    exact (hk.restrict hs.2.le).limit (hr.score_limit hc (fun n => (hh n).1.1) ht s)

theorem TestingData.logarithm (h : TestingData ρ w e F f K D σ τ s)
    (hs : 0 ≤ s) (hc : 0 < c) (hr : RegularDensity p g c B C)
    {v : ℝ × Cell d → ℝ} (hv : LipschitzTest p v g C) (hw : WeakHeat σ g v b C s)
    (hb : SourceBound F b R s)
    (hk : PairLimit ρ K (fun n => testGradient (mollifiedTest (fun z => Real.log (p z)) n))
      (quotientGradient p g) s) :
    Admissible ρ w e F f K D σ τ s (logFields e σ p b g) := by
  have hl := hw.log h.basis hv hc hr.lower (ae_of_all _ hr.slices)
  have hf := hb.log h.basis hv hc hr.lower σ
  have ht := h.weak_test (p := fun z => Real.log (p z)) (b := logHeat e σ p b g)
    (g := quotientGradient p g) hs (hv.log hc hr.lower) hl hf hk
  exact ht

theorem TestingData.log_average (h : TestingData ρ w e F f K D σ τ s)
    (hs : 0 ≤ s) (hc : 0 < c) (hr : RegularDensity p g c B C) (hb : SourceControl F b R)
    (hbal : HeatBalance p b g σ t) {a : ℝ} (ha : 0 < a) (ht : s+a ≤ t)
    (hk : PairLimit ρ K (fun n => testGradient (smoothLogAverage a p n)) (averageScore a p g) s) :
    Admissible ρ w e F f K D σ τ s (averageFields e σ a p b g) := by
  have hu := hr.average ha
  have hv := hr.averaged_test ha
  have hw := hbal.average hr hb ha ht
  exact h.logarithm hs hc hu hv hw (hb.average ha s) hk

theorem TestingData.log_limit (h : TestingData ρ w e F f K D σ τ s)
    (hs : 0 ≤ s) (hc : 0 < c) (hr : RegularDensity p g c B C) (hb : SourceControl F b R)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop (𝓝[>] 0))
    (hu : ∀ n, Admissible ρ w e F f K D σ τ s (averageFields e σ (a n) p b g))
    (hk : PairLimit ρ K (fun n => averageScore (a n) p g) (quotientGradient p g) s) :
    Admissible ρ w e F f K D σ τ s (logFields e σ p b g) := by
  have hsrc (n) := (hb.average (ha n) s).log h.basis (hr.averaged_test (ha n)) hc
    (hr.average (ha n)).lower σ
  have hlim := source_limit (U := fun n => logHeat e σ (timeAverage (a n) p)
    (timeAverage (a n) b) (averageGradient (a n) g)) (b := logHeat e σ p b g) hsrc
    (hr.heat_limit hc hb ha ht e σ s) h.probability h.field
  exact h.limit (Q := fun n => averageFields e σ (a n) p b g) hs hu
    (hr.value_limit hc ha ht s) (hr.score_limit hc ha ht s) hk hlim

theorem TestingData.log_test (h : TestingData ρ w e F f K D σ τ t)
    (hc : 0 < c) (hr : RegularDensity p g c B C) (hb : SourceControl F b R)
    (hbal : HeatBalance p b g σ t) (hk : LogPairLimit ρ K p g t) :
    Admissible ρ w e F f K D σ τ t (logFields e σ p b g) := by
  apply Admissible.extend
  intro s hs
  have hu := h.restrict hs.2.le
  obtain ⟨hh, ht⟩ := averageScale_spec hs.2
  exact hu.log_limit hs.1.le hc hr hb (fun n => (hh n).1.1) ht
    (fun n => hu.log_average hs.1.le hc hr hb hbal (hh n).1.1 (hh n).2
      (hk.smooth s hs _ (hh n).1 (hh n).2)) (hk.average s hs)

theorem TestingData.log_of_current (h : TestingData ρ w e F f K D σ τ t)
    (hc : 0 < c) (hr : RegularDensity p g c B C) (hb : SourceControl F b R)
    (hbal : HeatBalance p b g σ t) (hk : PairCurrent ρ K t) :
    Admissible ρ w e F f K D σ τ t (logFields e σ p b g) :=
  h.log_test hc hr hb hbal (hk.log hr hc)

end JabinWang.Inviscid
