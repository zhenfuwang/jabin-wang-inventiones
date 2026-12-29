import JabinWang.JFA.Sublinear
import JabinWang.JFA.EmpiricalLimit

/-!
# Almost sure weak convergence for explicit sample sizes

A reciprocal summability condition suffices for every joint realization.
In particular one may take the squares, independently of the time, the
kernel and the coupling of the particle systems of different sizes.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

namespace IndependentLimit
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ ν : Measure (Phase V)} {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
    {f : Phase V → ℝ} {X G : Phase V → V} {q : ℝ → Phase V → ℝ}
    {Y : Point V → V} {S : ℝ → Phase V → V}
    {u : ∀ n : ℕ, (Fin n → Phase V) → ℝ}
    {P : ∀ n : ℕ, ℝ → (Fin n → Phase V) → ℝ}
    {U : ∀ n : ℕ, ℝ → (Fin n → Phase V) → Fin n → V}
    {K : V → V → V} {B : ∀ n : ℕ, Boundary (Fin n → Phase V)}
    {τ : ℕ → ℝ} {r σ T δ θ : ℝ}
    {R : ℝ} (h : IndependentLimit μ K e f q P U σ r T R B)
include h

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem summable_rate {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hs : Summable (fun n => 1 / (a n : ℝ))) :
    Summable (fun n => |empiricalRate (fun N => uniformKL μ (P N) q T) (a n)|) := by
  refine (hs.mul_left (envelope R T + 1)).of_norm_bounded_eventually_nat ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.uniform_bound hn)
  have hp : 0 < envelope R T := envelope_pos R T
  rw [ENNReal.toReal_ofReal (by positivity)] at hu
  have hc : (1:ℝ) ≤ a n := by exact_mod_cast hn
  have hv : 1 / (a n : ℝ)^2 ≤ 1 / (a n : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  simp only [empiricalRate,Real.norm_eq_abs,abs_abs]
  rw [abs_of_nonneg (by positivity)]
  exact (add_le_add hu hv).trans_eq (by ring)

variable [SigmaFinite μ] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    [IsProbabilityMeasure m] (hq : DensityPath μ q T) {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : ∀ N : ℕ, Ω → Fin N → Phase V}
    (hx : ∀ᶠ N in atTop, MeasurePreserving (x N) m (lawOfDensity (iid μ N) (P N t)))

include hq ht hx

theorem empirical_summable {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hs : Summable (fun n => 1 / (a n : ℝ))) :
    ∀ᵐ ω ∂m, Tendsto (fun n => sampleLaw (hq.density t ht).asProbability (a n) (x (a n) ω))
      atTop (𝓝 (hq.density t ht).asProbability) := by
  have hd := weak_data_of_solutions h.solutions (ht.1.trans ht.2)
  exact h.chaos.empirical_along (hd.mono fun _ hN => hN.path.density) hq.density
    ha (h.summable_rate ha hs) ht hx

theorem empirical_squares :
    ∀ᵐ ω ∂m, Tendsto (fun n : ℕ =>
      sampleLaw (hq.density t ht).asProbability (n^2) (x (n^2) ω))
        atTop (𝓝 (hq.density t ht).asProbability) := by
  apply h.empirical_summable hq ht hx (a := fun n => n^2) (tendsto_pow_atTop (by decide))
  simpa only [Nat.cast_pow] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)

end IndependentLimit

end
end JabinWang.JFA
