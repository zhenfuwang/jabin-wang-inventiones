import JabinWang.EntropyDual

/-!
# Lower bounds along a filter from affine minorants
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {l : Filter ι} {f g : ι → ℝ} {a b : ℝ}

/-- Every strict lower bound of the limit is eventually valid. -/
def Lower (l : Filter ι) (f : ι → ℝ) (a : ℝ) : Prop :=
  ∀ b, b < a → ∀ᶠ i in l, b < f i

namespace Lower

theorem of_tendsto (h : Tendsto f l (𝓝 a)) : Lower l f a :=
  fun _ hb => h.eventually (lt_mem_nhds hb)

theorem of_minorant (h : Tendsto g l (𝓝 a)) (hgf : ∀ i, g i ≤ f i) : Lower l f a :=
  fun _ hb => (h.eventually (lt_mem_nhds hb)).mono fun i hi => lt_of_lt_of_le hi (hgf i)

theorem add (h : Lower l f a) (k : Lower l g b) : Lower l (fun i => f i + g i) (a + b) := by
  intro c hc
  filter_upwards [h ((a - b + c) / 2) (by linarith),
    k ((b - a + c) / 2) (by linarith)] with i hi hj
  linarith

theorem sum {J : Type*} (s : Finset J) {F : J → ι → ℝ} {A : J → ℝ}
    (h : ∀ j, Lower l (F j) (A j)) :
    Lower l (fun i => ∑ j ∈ s, F j i) (∑ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (of_tendsto (tendsto_const_nhds (x := (0 : ℝ)) (f := l)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem bound [l.NeBot] (h : Lower l f a) (hb : ∀ᶠ i in l, f i ≤ b) : a ≤ b := by
  by_contra! he
  obtain ⟨_, ht, hu⟩ := ((h b he).and hb).exists
  exact ht.not_ge hu

theorem nonpos [l.NeBot] (h : Lower l f a)
    (hb : ∀ ε, 0 < ε → ∀ᶠ i in l, f i ≤ ε) : a ≤ 0 := by
  by_contra! he
  exact (half_lt_self he).not_ge (h.bound (hb _ (half_pos he)))

end Lower

/-- Bounded affine tests approximate the target nonnegative integrand. -/
def Minorized (μ : Measure Ω) (l : Filter ι) (f : ι → ℝ) (g : Ω → ℝ) : Prop :=
  Measurable g ∧ ∃ F : ℕ → Ω → ℝ, (∀ n, Integrable (F n) μ) ∧
    (∀ n, 0 ≤ᵐ[μ] F n) ∧
    (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x))) ∧
    ∀ n, Lower l f (∫ x, F n x ∂μ)

theorem Minorized.bound {G : Ω → ℝ} [l.NeBot] (h : Minorized μ l f G)
    (hb : ∀ᶠ i in l, f i ≤ b) : Integrable G μ ∧ (∫ x, G x ∂μ) ≤ b := by
  obtain ⟨hm, _, hi, hp, ht, he⟩ := h
  exact fatou_bound hi hp hm ht (fun n => (he n).bound hb)

theorem Minorized.lower {G : Ω → ℝ} (h : Minorized μ l f G) :
    Lower l f (∫ x, G x ∂μ) := by
  obtain ⟨hm, F, hi, hp, ht, he⟩ := h
  intro c hc
  obtain ⟨n, hn⟩ : ∃ n, c < ∫ x, F n x ∂μ := by
    by_contra! hb
    exact hc.not_ge (fatou_bound hi hp hm ht hb).2
  exact he n c hn

end JabinWang.Existence
