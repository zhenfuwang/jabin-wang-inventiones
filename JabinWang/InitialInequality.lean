import JabinWang.InitialEstimates
import JabinWang.Theorem1Interior

/-!
# The real inequality of Theorem 1 with prescribed initial data
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}

/-- The right hand side of Theorem 1 determined by the initial law and
the reference. It involves no values of the evolving particle density. -/
noncomputable def FirstOrder.initialUpper (a : (Fin N → Cell d) → ℝ)
    (r : ℝ → Cell d → ℝ) (κ : KernelDistribution d) (f : Cell d → ℝ)
    (T σ σN c : ℝ) : ℝ → ℝ :=
  let M := 16 * constant d σ (normalizedEntropy N (Measure.pi fun _ => torusVolume d) a)
    (divergenceCost σ σN (divergenceSize f)) c (size r T)
  entropyUpperBound N (particleEntropy (torusVolume d) a (r 0)) M (kernelNorm κ) σ σN

namespace InitialFamily

variable {Regular : (ℝ → Cell d → ℝ) → Prop}
variable (h : InitialFamily p ρ r v e F f κ T σ c τ Regular)
include h

theorem upper (hn : 0 < N) :
    FirstOrder.upper (ρ N) r κ f T σ (τ N) c = FirstOrder.initialUpper (p N) r κ f T σ (τ N) c := by
  have hi := h.initial_law hn
  have he : normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ N 0) =
      normalizedEntropy N (Measure.pi fun _ => torusVolume d) (p N) := by
    apply congrArg (· / (N : ℝ))
    apply integral_congr_ae
    filter_upwards [hi] with x hx
    rw [hx]
  dsimp only [FirstOrder.upper,FirstOrder.coefficient,FirstOrder.initialUpper]
  rw [he,particleEntropy_congr_law _ hi]

/-- Both the integrability of the log ratio against the particle law
and the numerical bound hold at every time, including the endpoints. -/
theorem inequality (hn : 0 < N) (hle : σ ≤ τ N) (s : ℝ) (hs : s ∈ Icc 0 T) :
    EntropyAt (ρ N s) (v s) (FirstOrder.initialUpper (p N) r κ f T σ (τ N) c s) := by
  have hw := (h.solution N hn).choose_spec
  have hp := hw.toProbabilityData
  have hi := h.initial_kl h.time.le hn hp
  have hh := (h.law N hn).original hle
  have hu := hh.2 s hs
  rw [FirstOrder.extendedUpper_eq hn h.time.le h.diffusion hs.1 h.toReferenceVersion hp
    (hi.1.mp (h.initialKL_finite hn))] at hu
  have ha : 0 ≤ FirstOrder.upper (ρ N) r κ f T σ (τ N) c s := by
    have hM : 0 ≤ FirstOrder.coefficient (ρ N) r f T σ (τ N) c :=
      FirstOrder.coefficient_nonneg h.diffusion hp
    have he := ENNReal.toReal_nonneg.trans_eq hi.2
    have hs' := hs.1
    unfold FirstOrder.upper entropyUpperBound
    positivity
  have hf := particleKL_formula hn (ae_of_all _ (hw.nonneg s)) (hw.mass s hs)
    (ae_of_all _ (h.pos hs)) (h.density s hs).2
  rw [← h.upper hn]
  refine ⟨hf.1.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu),?_⟩
  rw [← hf.2]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal ha)

theorem continuous_estimates
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ)) (N : ℕ) :
    intervalKL (ρ N) r T = intervalKL (ρ N) v T ∧
    ∀ k, intervalMarginalError k (ρ N) r T = intervalMarginalError k (ρ N) v T := by
  have he := h.eq_of_continuous h.time hr h.agree
  constructor
  · exact iSup_congr fun s => iSup_congr fun hs => by rw [he hs]
  exact fun k => iSup_congr fun s => iSup_congr fun hs => by rw [he hs]

end InitialFamily

end JabinWang
