import JabinWang.JFA.WeakScore
import JabinWang.JFA.TimeIntegral
import JabinWang.VacuumEntropy

/-!
# From the Boltzmann inequality and the log test to relative entropy

The hypotheses keep the entropy inequality for the weak solution separate
from the linear test against the reference. Neither one contains relative
entropy. All quantities here are extensive, before division by N.
-/

namespace JabinWang.JFA

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y}

def laws (m : Measure Y) (p : ℝ → Y → ℝ) (s : ℝ) := lawOfDensity m (p s)

/-- Expected log density, with expectation taken under p. -/
def logMean (m : Measure Y) (p q : Y → ℝ) : ℝ :=
  ∫ y, Real.log (q y) ∂lawOfDensity m p

/-- Integrability of the two logs and the one-sided support condition. -/
structure LogPair (m : Measure Y) (p q : Y → ℝ) : Prop where
  left : Density m p
  right : Density m q
  support : ∀ᵐ y ∂m, q y = 0 → p y = 0
  self : Integrable (fun y => Real.log (p y)) (lawOfDensity m p)
  cross : Integrable (fun y => Real.log (q y)) (lawOfDensity m p)

namespace LogPair

variable {u v : Y → ℝ} (h : LogPair m u v)
include h

theorem dominated : DominatedDensities m u v :=
  ⟨h.left.measurable, h.right.measurable, h.left.ae_nonneg, h.right.ae_nonneg,
    h.left.mass, h.right.mass, h.support⟩

theorem log_identity : (fun y => Real.log (u y / v y)) =ᵐ[lawOfDensity m u]
    (fun y => Real.log (u y) - Real.log (v y)) := by
  refine (ae_withDensity_iff h.left.measurable.ennreal_ofReal).mpr ?_
  filter_upwards [h.support] with y hy hu
  have hn : u y ≠ 0 := fun he => hu (by simp [he])
  exact Real.log_div hn (mt hy hn)

theorem finite : densityKL m u v ≠ ∞ := by
  rw [h.dominated.formula.1, ← h.left.weighted]
  exact (h.self.sub h.cross).congr h.log_identity.symm

theorem entropy_eq :
    (densityKL m u v).toReal = logMean m u u - logMean m u v := by
  rw [h.dominated.formula.2, ← h.left.integral (fun y => Real.log (u y / v y)),
    integral_congr_ae h.log_identity, integral_sub h.self h.cross]
  rfl

end LogPair

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p q : ℝ → Y → ℝ} {U S : ℝ → Y → ι → V} {w : ℝ → ℝ} {τ σ T t : ℝ}

def fisher (τ : ℝ) (U : ℝ → Y → ι → V) (s : ℝ) := dissipation τ (U s)

def scoreCost (c : V → V → ℝ) (U S : ℝ → Y → ι → V) (s : ℝ) := scoreSum c (U s) (S s)

/-- Two separate facts at a time trace, the entropy inequality and the
lower bound from testing with the log reference after integration by parts.
The latter is an equality for an exact positive reference solution. -/
structure BalanceAt (m : Measure Y) (p q : ℝ → Y → ℝ) (U S : ℝ → Y → ι → V)
    (w : ℝ → ℝ) (τ σ t : ℝ) : Prop where
  logs : LogPair m (p t) (q t)
  entropy : logMean m (p t) (p t) + accumulated (laws m p) (fisher τ U) t ≤
    logMean m (p 0) (p 0)
  tested : logMean m (p 0) (q 0) + (∫ s in (0 : ℝ)..t, w s) +
    accumulated (laws m p) (scoreCost (crossDiff τ σ) U S) t ≤ logMean m (p t) (q t)

/-- Initial data, integrable terms and almost-everywhere time traces. -/
structure Balance (m : Measure Y) (p q : ℝ → Y → ℝ) (U S : ℝ → Y → ι → V)
    (w : ℝ → ℝ) (τ σ T : ℝ) : Prop where
  initial : LogPair m (p 0) (q 0)
  diss : PathIntegrable (laws m p) (fisher τ U) T
  cross : PathIntegrable (laws m p) (scoreCost (crossDiff τ σ) U S) T
  work : IntervalIntegrable w volume 0 T
  traces : ∀ᵐ s ∂volume.restrict (Icc 0 T), BalanceAt m p q U S w τ σ s

/-- Real relative entropy on the traces where it has been proved finite. -/
def entropy (m : Measure Y) (p q : ℝ → Y → ℝ) (t : ℝ) :=
  (densityKL m (p t) (q t)).toReal

namespace Balance

variable (h : Balance m p q U S w τ σ T)
  {loss : V → V → ℝ} (hl : DiffusionBound τ σ loss)
  (hi : PathIntegrable (laws m p) (scoreCost loss U S) T)

include h hl hi

/-- The relative entropy inequality follows from the sum of two raw
balances. The bound charges at most the loss over the full interval. -/
theorem comparison (ht : t ∈ Icc 0 T) (he : BalanceAt m p q U S w τ σ t) :
    entropy m p q t ≤ entropy m p q 0 + accumulated (laws m p) (scoreCost loss U S) T -
      (∫ s in (0 : ℝ)..t, w s) := by
  have hsum := h.diss.three_term h.cross hi ht (ae_of_all _ fun s =>
    ae_of_all _ fun y => (hl.sum (U s) (S s) y).2)
  have hmono := hi.monotone_time ht (ae_of_all _ fun s =>
    ae_of_all _ fun y => (hl.sum (U s) (S s) y).1)
  unfold entropy
  rw [he.logs.entropy_eq, h.initial.entropy_eq]
  linarith only [he.entropy, he.tested, hsum, hmono]

/-- A bound at any good endpoint, using the interaction estimate at
almost every intermediate time. -/
theorem gronwall {K d : ℝ} (hK : 0 ≤ K) (ht : t ∈ Icc 0 T)
    (he : BalanceAt m p q U S w τ σ t)
    (hw : ∀ᵐ s ∂volume.restrict (Icc 0 T), -w s ≤ K * (entropy m p q s + d)) :
    entropy m p q t + d ≤ Real.exp (K * t) *
      (entropy m p q 0 + accumulated (laws m p) (scoreCost loss U S) T + d) := by
  refine trace_gronwall ht.1 hK (restrict_interval h.work ht) ?_ (h.comparison hl hi ht he)
  refine restrict_time ?_ ht
  filter_upwards [h.traces, hw, ae_restrict_mem measurableSet_Icc] with s hs hws hst
  exact ⟨h.comparison hl hi hst hs, hws⟩

end Balance

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem zero_cost (P : ℝ → Measure Y) (U S : ℝ → Y → ι → V) (T : ℝ) :
    PathIntegrable P (scoreCost (fun _ _ => 0) U S) T ∧
    accumulated P (scoreCost (fun _ _ => 0) U S) T = 0 := by
  have hz : scoreCost (fun _ _ => 0) U S = (fun _ _ => 0) := by
    funext s y
    simp [scoreCost, scoreSum]
  rw [hz]
  exact ⟨PathIntegrable.zero P T, by simp [accumulated]⟩

end
end JabinWang.JFA
