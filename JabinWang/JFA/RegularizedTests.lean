import JabinWang.JFA.Dissipation

/-!
# Entropy comparison using only bounded log tests

For each positive floor the log reference is bounded, including on the
vacuum set. We first combine the entropy inequality with that test, then
remove the floor, and finally use the centered force bound.
-/

namespace JabinWang.JFA

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {ι Y Z X V : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Measure Y} {μ : Measure Z} {x : Y → ι → Z} {π : Z → X}
  {p : ℝ → Y → ℝ} {q : ℝ → Z → ℝ} {S : ℝ → Z → V}
  {A U : ℝ → Y → ι → V} {τ σ T t D B C M δ θ β : ℝ}

def joint (x : Y → ι → Z) (q : ℝ → Z → ℝ) (s : ℝ) := siteProd x (q s)

def siteField (x : Y → ι → Z) (S : ℝ → Z → V) (s : ℝ) (y : Y) (i : ι) := S s (x y i)

def regular (q : ℝ → Z → ℝ) (n : ℕ) (s : ℝ) := raised n (q s)

def regularScore (q : ℝ → Z → ℝ) (S : ℝ → Z → V) (n : ℕ) (s : ℝ) :=
  raisedScore n (q s) (S s)

def testWork (m : Measure Y) (x : Y → ι → Z) (p : ℝ → Y → ℝ)
    (A : ℝ → Y → ι → V) (S : ℝ → Z → V) (s : ℝ) :=
  ∫ y, work x (A s) (S s) y ∂laws m p s

/-- Uniform in time for one system. The constants and even the
weight may depend on the particle count. -/
def TailControl (m : Measure Y) (μ : Measure Z) (x : Y → ι → Z)
    (p : ℝ → Y → ℝ) (T : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ β ≥ 0, ∀ᵐ s ∂volume.restrict (Icc 0 T),
    ∃ W : Z → ℝ, TailWeight μ W β ∧ Integrable (siteSum x W) (laws m p s) ∧
      (∫ y, siteSum x W y ∂laws m p s) ≤ C

/-- The identity from the weak equation against the bounded test
log(q + η), summed over sites. A is the actual minus the mean drift. -/
structure LogTests (m : Measure Y) (x : Y → ι → Z) (p : ℝ → Y → ℝ)
    (q : ℝ → Z → ℝ) (U A : ℝ → Y → ι → V) (S : ℝ → Z → V)
    (τ σ T : ℝ) : Prop where
  work : ∀ n, IntervalIntegrable (testWork m x p A (regularScore q S n)) volume 0 T
  cross : ∀ n, PathIntegrable (laws m p)
    (scoreCost (crossDiff τ σ) U (siteField x (regularScore q S n))) T
  identity : ∀ n, ∀ t ∈ Icc 0 T,
    logMean m (p t) (joint x (regular q n) t) =
      logMean m (p 0) (joint x (regular q n) 0) +
        (∫ s in (0 : ℝ)..t, testWork m x p A (regularScore q S n) s) +
        accumulated (laws m p)
          (scoreCost (crossDiff τ σ) U (siteField x (regularScore q S n))) t

variable [MeasurableSpace V] [BorelSpace V]
  (hx : Sites m μ x) (hq : Reference μ π q S δ θ T)
  (hb : ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ B)
  (hp : Dissipates m p U τ T) (hi : LogPair m (p 0) (joint x q 0))
  (h : LogTests m x p q U A S τ σ T)
  (hd : LossBound (laws m p) U (siteField x S) τ σ T D)

include hx hq hb hp hi h hd

omit [BorelSpace V] in
/-- The regularized entropy inequality uses the true initial entropy.
No assumption on the support at t is used. -/
theorem cut_at (ht : t ∈ Icc 0 T) (he : DissipatesAt m p U τ t) :
    CutAt m p (joint x q) (fun n => joint x (regular q n))
      (fun n => testWork m x p A (regularScore q S n))
      ((B + 1) ^ Fintype.card ι) (entropy m p (joint x q) 0 + D) t := by
  have h0 := left_mem_Icc.mpr (ht.1.trans ht.2)
  refine ⟨he.density, hx.density (hq.density t ht), he.integrable,
    hx.floors (hq.density t ht) (hb t ht), ?_⟩
  intro n
  have hcost := hd.integrated ht hp.fisher (h.cross n) fun s hs y i =>
    raisedScore_le (hq.density s hs) n (S s) (x y i)
  have hle : logMean m (p 0) (joint x q 0) ≤ logMean m (p 0) (joint x (regular q n) 0) :=
    (hx.floors (hq.density 0 h0) (hb 0 h0)).mean_le hi n
  rw [cutEntropy, entropy, hi.entropy_eq]
  rw [h.identity n t ht]
  linarith only [he.entropy, hcost, hle]

variable [SecondCountableTopology V]
  (hw : TailControl m μ x p T) (hM : 0 ≤ M)
  (ha : ∀ᵐ s ∂volume.restrict (Icc 0 T), (∀ y i, ‖A s y i‖ ≤ M) ∧
     ∀ i, Measurable fun y => A s y i)

include hw hM ha

theorem bounded_test_comparison :
    ∃ c : ℝ, CutComparison m p (joint x q) (fun n => joint x (regular q n))
      (fun n => testWork m x p A (regularScore q S n)) (testWork m x p A S)
      ((B + 1) ^ Fintype.card ι) (entropy m p (joint x q) 0 + D) (M / δ) c T := by
  obtain ⟨c,hc,b,hb',hW⟩ := hw
  have hθ : 0 ≤ θ := zero_le_one.trans hq.one_le
  refine ⟨c + (θ + b) ^ Fintype.card ι, div_nonneg hM hq.positive.le,
    add_nonneg (add_nonneg ENNReal.toReal_nonneg hd.nonneg) (by positivity), h.work, ?_, ?_, ?_⟩
  · filter_upwards [hp.traces,ae_restrict_mem measurableSet_Icc] with s hs hst
    exact cut_at hx hq hb hp hi h hd hst hs
  · filter_upwards [hp.traces,ae_restrict_mem measurableSet_Icc,hW,hq.score,ha]
      with s hs hst hWs hS ha'
    obtain ⟨W,hW',hw',hc'⟩ := hWs
    intro n
    exact (work_coarse hx (hq.density s hst) (hb s hst) hS.1.measurable hS.2
      hW' hw' hc' hM ha'.1 ha'.2 hs.density hs.integrable n).2
  · filter_upwards [ae_restrict_mem measurableSet_Icc,hW,hq.score,ha]
      with s hst hWs hS ha'
    obtain ⟨W,hW',hw',hc'⟩ := hWs
    exact work_converges hx (hq.density s hst) (hb s hst) hS.1.measurable hS.2
      hW' hw' hc' hM ha'.1 ha'.2

/-- The limiting estimate requires no initial or final lower bound on q,
and no squared score of q under p in the equal diffusion case. -/
theorem bounded_test_stability {L d : ℝ} (ht : t ∈ Icc 0 T)
    (he : DissipatesAt m p U τ t) (hL : 0 ≤ L)
    (hA : ∀ᵐ s ∂volume.restrict (Icc 0 T), LogPair m (p s) (joint x q s) →
      -testWork m x p A S s ≤ L * (entropy m p (joint x q) s + d)) :
    LogPair m (p t) (joint x q t) ∧ entropy m p (joint x q) t + d ≤
      Real.exp (L * t) * (entropy m p (joint x q) 0 + D + d) := by
  obtain ⟨_,hc⟩ := bounded_test_comparison hx hq hb hp hi h hd hw hM ha
  exact hc.sharp ht (cut_at hx hq hb hp hi h hd ht he) hL hA

end
end JabinWang.JFA
