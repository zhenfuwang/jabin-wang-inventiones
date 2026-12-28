import JabinWang.ShearAutomaticCost

/-!
# A criterion for every finite-entropy datum at any fixed particle count
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

open EntropyTests

variable {a b : ℝ}

theorem ExponentialCost.admissible (h : ExponentialCost g) (hN : 0 < N)
    (hg : Speed g) (hp : FiniteEntropyDensity (base N m) p) : Admissible p g 1 1 := by
  rcases le_or_gt m 1 with hm|hm
  · exact admissible_low (by omega) hN hp hg
  exact (admissible_cost_iff hm hp hg.measurable hg.integrable).mpr (h.finite hg.integrable hp)

theorem exponential_test_iff (hN : 0 < N) (hg : Speed g) (ha : 0 < a) (ha' : a ≤ 1) :
    ExponentialCost g ↔ ∀ p : State N m → ℝ, NearUniform p a → Admissible p g 1 1 := by
  refine ⟨fun h _ hp => h.admissible hN hg hp.finite,fun h => ?_⟩
  rcases le_or_gt m 1 with hm|hm
  · exact exponential_low (by omega) hg.measurable hg.integrable
  exact (exponential_iff_near hm hN hg.integrable ha ha').mpr fun p hp =>
    (admissible_cost_iff hm hp.finite hg.measurable hg.integrable).mp (h p hp)

theorem exponential_admissible_iff (hN : 0 < N) (hg : Speed g) :
    ExponentialCost g ↔
      ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p → Admissible p g 1 1 :=
  ⟨fun h _ hp => h.admissible hN hg hp,fun h =>
    (exponential_test_iff hN hg one_pos le_rfl).mpr fun p hp => h p hp.finite⟩

theorem exponential_power_iff (hg : Speed g) (hu : Controlled g a) (hl : Dominates g a)
    (hm : a < m) : ExponentialCost g ↔ a ≤ 2 := by
  constructor
  · intro h
    by_contra! ha
    have hm' : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
    let b := (m:ℝ)+2-a
    have hb : 0 ≤ b := by unfold b; linarith
    have hd : b < m := by unfold b; linarith
    have hp := (initial_finite (by decide : 0 < 1) hm' hb hd).1
    have hi := (admissible_moment_iff one_pos hp hg hu hl ha hm).mp
      (h.admissible one_pos hg hp)
    have hx := (initial_moment one_pos hm' (sub_nonneg.mpr ha.le) hb hd).mp hi
    unfold b at hx
    linarith
  intro h
  rcases le_or_gt m 2 with hm'|hm'
  · exact exponential_low hm' hg.measurable hg.integrable
  exact exponential_form hg ((form_iff (by omega) hg.measurable hu hl).mpr ⟨hm,h⟩)

theorem exponential_form_iff_power (hm : 0 < m) (hg : Speed g)
    (hu : Controlled g a) (hl : Dominates g a) (hd : a < m) :
    ExponentialCost g ↔ FormMultiplier g := by
  rw [exponential_power_iff hg hu hl hd,form_iff hm hg.measurable hu hl,and_iff_right hd]

end Shear

end

end JabinWang
