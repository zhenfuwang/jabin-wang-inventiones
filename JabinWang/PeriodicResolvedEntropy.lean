import JabinWang.PeriodicDualAveraging
import JabinWang.PeriodicRigidity

/-!
# Propagation of entropy duality for a restricted family of tests
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {C D : ℝ → Axis N d → ℝ} {μ : ℝ → Config N d → ℝ}
  {B ε : ℝ}

variable {A : (Config N d → ℝ) → Prop}

/-- The entropy can be recovered from the smooth tests in this class. -/
def DeterminesEntropy (A : (Config N d → ℝ) → Prop) (p : Config N d → ℝ) : Prop :=
  ∀ r : ℝ, (∀ φ, JointPeriodicTest φ → A φ →
    entropyTest (base N d) p (fun _ => 1) φ ≤ r) → entropyIntegral p ≤ r

/-- For each initial observable in the class, use a kernel that resolves
that observable and the drift. Reflected translates and averages of
arbitrary smooth tests must both belong to the class. -/
def Resolving (A : (Config N d → ℝ) → Prop) (b : Axis N d → Config N d → ℝ) : Prop :=
  ∀ φ, JointPeriodicTest φ → A φ → ∀ ε > (0:ℝ), ∃ k,
    Resolution k b ε ∧ (∀ x, A (fun y => k (x-y))) ∧
    (∀ ψ, JointPeriodicTest ψ → A (convolve k ψ)) ∧
    ∀ x y, k (x-y) ≠ 0 → |φ x - φ y| ≤ ε

theorem resolving_all (hb : ∀ a, JointPeriodicTest (b a)) :
    Resolving (fun _ => True) b := by
  intro φ hf _ ε hε
  obtain ⟨n,hk,hn⟩ := ((bump_resolution hb hε).and (close_of_bump hf hε)).exists
  exact ⟨_,hk,fun _ => trivial,fun _ _ => trivial,hn⟩

theorem determines_all (hp : ∀ x, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (hmp : Measurable p) : DeterminesEntropy (fun _ => True) p :=
  fun _ hr => (entropy_bound hp hm hmp fun φ hf => hr φ hf trivial).2

theorem determines_uniform (hz : A (fun _ => 0))
    (hp : p =ᵐ[base N d] fun _ => 1) : DeterminesEntropy A p := by
  have he : entropyIntegral p = 0 := by
    refine (integral_congr_ae (hp.mono fun _ hx => congrArg entropy hx)).trans ?_
    simp [entropy]
  intro r hr
  rw [he]
  simpa [entropyTest] using hr _ (JointPeriodicTest.const 0) hz

/-- If the terminal tests have an upper bound r, then their shortfall
relative to the full entropy is bounded by the excess in production.
The result allows nonuniform initial laws. -/
theorem Budget.transfer (h : Budget ρ C T) (ht : 0 ≤ T)
    (hb : ∀ a, JointPeriodicTest (b a)) (hσ : 0 ≤ σ) (ha : Resolving A b)
    (he : ∀ φ, JointPeriodicTest φ → A φ → BalanceOn ρ b σ T φ)
    (h₀ : DeterminesEntropy A (ρ 0))
    (hr : ∀ φ, JointPeriodicTest φ → A φ →
      entropyTest (base N d) (ρ T) (fun _ => 1) φ ≤ r) :
    entropyIntegral (ρ 0) ≤ production ρ b σ T C + r - entropyIntegral (ρ T) := by
  refine h₀ _ fun φ hf hφ => ?_
  obtain ⟨B,hB⟩ := drift_bound hb
  let g (ε : ℝ) := production ρ b σ T C + r - entropyIntegral (ρ T) +
    ε * (∫ s in (0:ℝ)..T, loss B C s) + (ε^2)^2 + ε - ε^2 * ∫ x, φ x ∂base N d
  have hc : Continuous g := by unfold g; fun_prop
  have hv : g 0 = production ρ b σ T C + r - entropyIntegral (ρ T) := by simp [g]
  have hl : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← hv]
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
  obtain ⟨k,hk,hs,hu,hn⟩ := ha φ hf hφ ε hε
  have heq : Tested ρ b σ T k := fun x => he _ (hk.test.reflect x) (hs x)
  have h0 := left_mem_Icc.mpr ht
  have hT := right_mem_Icc.mpr ht
  have hi := hk.toAveraging.initial_lower hf (h.nonneg 0 h0) (h.mass 0 h0) hε hn
  obtain ⟨ψ,hψ,hj⟩ := hk.toAveraging.terminal_upper (h.nonneg T hT) (h.mass T hT)
    (pow_pos (show 0 < ε from hε) 2)
  have hq := hr _ (convolve_test hk.test hψ.integral) (hu ψ hψ)
  unfold g
  linarith only [hi,hj,hq,h.regularized_change ht hb hB hε hσ hk heq]

theorem Budget.recover (h : Budget ρ C T) (ht : 0 ≤ T)
    (hb : ∀ a, JointPeriodicTest (b a)) (hσ : 0 ≤ σ) (ha : Resolving A b)
    (he : ∀ φ, JointPeriodicTest φ → A φ → BalanceOn ρ b σ T φ)
    (h₀ : DeterminesEntropy A (ρ 0)) (hp : production ρ b σ T C ≤ entropyIntegral (ρ 0)) :
    production ρ b σ T C = entropyIntegral (ρ 0) ∧ DeterminesEntropy A (ρ T) := by
  constructor
  · refine hp.antisymm (h₀ _ fun φ hf hφ => h.reverse_test ht hb hσ hf ?_)
    intro ε hε
    obtain ⟨k,hk,hs,_,hn⟩ := ha φ hf hφ ε hε
    exact ⟨_,hk,fun x => he _ (hk.test.reflect x) (hs x),hn⟩
  · intro r hr
    linarith only [h.transfer ht hb hσ ha he h₀ hr,hp]

theorem DeterminesEntropy.small_gap (h : DeterminesEntropy A p)
    (hp : FiniteEntropyDensity (base N d) p) (hε : 0 < ε) :
    ∃ φ, JointPeriodicTest φ ∧ A φ ∧ entropyGap (base N d) p φ < ε := by
  by_contra! hn
  have hu := h (logPairing (base N d) p p - ε) (fun φ hf hφ => le_sub_comm.mpr (hn φ hf hφ))
  rw [entropyIntegral_eq hp.mass hp.finite] at hu
  linarith

end PeriodicFlow

end JabinWang
