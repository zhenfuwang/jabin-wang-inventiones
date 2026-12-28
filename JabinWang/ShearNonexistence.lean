import JabinWang.ShearInitial
import JabinWang.ShearScaling
import JabinWang.CompactEntropy

/-!
# Failure of particle existence with bounded divergence alone
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ} {s : ℝ}

/-- Nonexistence concerns the usual integrable weak actions in (6).
It is independent of the version of the initial density. -/
def NoFlow (e : Fin (m+1) → E) (F : Cell (m+1) → E) (κ : KernelDistribution (m+1))
    (p : State N m → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (σ : ℝ) (ρ : ℝ → State N m → ℝ),
    ρ 0 =ᵐ[base N m] p → ProbabilityData ρ T → ¬ CompactParticleEquation ρ e F κ σ T

theorem NoFlow.no_entropy {F : Cell (m+1) → E} {p : State N m → ℝ}
    (h : NoFlow e F κ p) (hT : 0 < T) (hi : ρ 0 =ᵐ[base N m] p) {f : Cell (m+1) → ℝ} :
    ¬ EntropySolution ρ e F f κ σ T := by
  rintro ⟨_,hw⟩
  exact h T hT σ ρ hi hw.toProbabilityData hw.equation

/-- A single biased particle at a random label suffices, for every
positive particle count. Its location need not be observable. -/
theorem no_flow (hN : 0 < N) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : b < m)
    (hab : (m:ℝ) + 2 ≤ a + b) (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hk : Parallel κ)
    (hg : Measurable g) (hl : Dominates g a) :
    NoFlow e (field e g) κ (initial N m b) := by
  intro T hT σ ρ hi hp
  let i : Fin N := ⟨0,hN⟩
  refine no_equation hm ha hb hab hT σ e hk hg hl hp i
    (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) (mass_pos hm hb hd))) ?_
  filter_upwards [hi] with x hx
  exact (initial_dominates hm hb hd i x).trans_eq hx.symm

/-- For every q below half the transverse dimension choose exponents
on the critical line, with both powers integrable. -/
theorem exponents (hm : 2 < m) {q : ℝ} (hq : 0 < q) (hq' : 2 * q < m) :
    ∃ a b : ℝ, 2 < a ∧ a < m ∧ a * q < m ∧ 2 < b ∧ b < m ∧ (m:ℝ) + 2 = a + b := by
  have he : (2:ℝ) < m := by exact_mod_cast hm
  obtain ⟨a,ha,hd⟩ := exists_between (lt_min he ((lt_div_iff₀ hq).mpr hq'))
  have hu := lt_min_iff.mp hd
  exact ⟨a,m + 2 - a,ha,hu.1,(lt_div_iff₀ hq).mp hu.2,by linarith [hu.1],by linarith,by ring⟩

/-- A single drift and a single sequence of symmetric probability
densities work on every positive time interval and for every positive
viscosity. The nonexistence statement even allows arbitrary viscosity. -/
theorem small_counterexample (hm : 2 < m) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    {q ε : ℝ} (hq : 0 < q) (hq' : 2 * q < m) (hε : 0 < ε) :
    ∃ (F : Cell (m+1) → E) (p : ∀ N, State N m → ℝ) (C : ℝ≥0∞),
      BoundedDivergence F 0 e ∧ eLpNorm F (ENNReal.ofReal q) (torusVolume (m+1)) <
        ENNReal.ofReal ε ∧ C ≠ ⊤ ∧
      Tendsto (fun N => particleKL (torusVolume (m+1)) (p N) (fun _ => 1)) atTop (𝓝 0) ∧
      ∀ N, 0 < N → Measurable (p N) ∧ ExchangeableDensity (torusVolume (m+1)) (p N) ∧
        FiniteEntropyDensity (base N m) (p N) ∧ absoluteKL (base N m) (p N) ≤ C ∧
        particleKL (torusVolume (m+1)) (p N) (fun _ => 1) ≤ C / N ∧
        ∀ κ, Parallel κ → NoFlow e F κ (p N) := by
  obtain ⟨a,b,ha,ha',haq,hb,hb',hab⟩ := exponents hm hq hq'
  have hm' : 0 < m := by omega
  have hb₀ : 0 ≤ b := by linarith
  obtain ⟨t,ht,hsmall⟩ := small hm' e.orthonormal hq haq hε
  have hf := bias_finite hm' hb₀ hb'
  refine ⟨field e (profile t a),fun N => initial N m b,
    absoluteKL (torusVolume (m+1)) (bias b),profile_divergence hm' ha' e.orthonormal t,
    hsmall,(absoluteKL_formula hf.nonneg hf.mass).1.mpr hf.finite,
    initial_chaos hm' hb₀ hb',fun n hn => ?_⟩
  have hinit := initial_finite hn hm' hb₀ hb'
  exact ⟨initial_measurable _ _ _,symmetric _ _ _,hinit.1,hinit.2,initial_KL hn hm' hb₀ hb',
    fun _ hk => no_flow hn hm' (by linarith : 0 ≤ a) hb₀ hb' hab.le e hk
      (profile_measurable _ _ _) (profile_dominates _ ht a)⟩

end

end Shear

end JabinWang
