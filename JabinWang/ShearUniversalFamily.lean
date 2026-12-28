import JabinWang.ShearUniversalFailure

/-!
# Universal solvability tested on chaotic initial families
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m : ℕ} {T σ c A B : ℝ} {g : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : ∀ N, State N m → ℝ} {ρ : ∀ N, ℝ → State N m → ℝ} {w : ∀ N, Fin N → Slab N m → E}
  {r : ℝ → Cell (m+1) → ℝ} {P : Set ℝ} {τ : ℕ → ℝ}

variable {a : ℝ}

theorem ExponentialCost.family (hg : ExponentialCost g)
    (hT : 0 < T) (hτ : ∀ N, 0 < N → 0 < τ N)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A)
    (hp : ∀ N, 0 < N → FiniteEntropyDensity (base N m) (p N)) :
    ∃ ρ w, CriticalLaws p ρ w e (field e g + H) f κ T τ :=
  (transverse_family_iff hT hτ e hk hd hK h hp).mpr
    fun N hN => hg.admissible hN (h.speed e) (hp N hN)

/-- Even existence along an unbounded subsequence for each initial
family converging in total entropy forces the exponential criterion. -/
theorem exponential_subsequence_iff (hT : 0 < T) (hτ : ∀ N, 0 < N → 0 < τ N)
    (ha : 0 < a) (ha' : a ≤ 1)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) :
    ExponentialCost g ↔ ∀ p : ∀ N, State N m → ℝ,
      (∀ N, 0 < N → NearUniform (p N) a) →
      Tendsto (fun N => absoluteKL (base N m) (p N)) atTop (𝓝 0) →
      ∃ᶠ N in atTop, ∃ ρ, EntropySolution ρ e (field e g + H) f κ (τ N) T ∧
        ρ 0 =ᵐ[base N m] p N := by
  constructor
  · intro hg p hp _
    obtain ⟨ρ,w,hu⟩ := hg.family hT hτ e hk hd hK h (p := p)
      (fun N hN => (hp N hN).finite)
    refine Eventually.frequently ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hr := hu.theorem1 e hk hd h.divergence N hN
    exact ⟨ρ N,⟨w N,hr.toCompactEntropySolution⟩,hr.initial_law⟩
  intro hall
  by_contra he
  obtain ⟨p,ht,_,hp⟩ := universal_failure h.measurable (h.speed e).integrable he ha ha' e
  apply hall p (fun N hN => (hp N hN).1) ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact ((hp N hN).2 T hT (τ N) (hτ N hN) κ K B hK).2 hk hd H f A h

end Shear

end

end JabinWang
