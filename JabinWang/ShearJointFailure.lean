import JabinWang.ShearJointEntropy

/-!
# Small total entropy and failure of the particle equation
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

variable {m N : ℕ} {T σ c B C : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ} {κ : KernelDistribution (m+1)}
  {p : ∀ N, State N m → ℝ} {ρ : ∀ N, ℝ → State N m → ℝ}
  {w : ∀ N, Fin N → Slab N m → E}
  {r v : ℝ → Cell (m+1) → ℝ} {τ : ℕ → ℝ}


variable {a b t : ℝ}

theorem tilted_no_flow (hN : 0 < N) (hm : 2 < m)
    (hb : 0 ≤ b) (hd : b < m) (ha : 0 ≤ a) (ha' : a < m) (ht : 0 < t)
    (hab : (m : ℝ) + 2 ≤ a + b) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hp : Parallel κ) :
    NoFlow e (field e (profile t a)) κ (tilted N m b) := by
  have hm' : 0 < m := by omega
  have h₂ : 2 < a := by linarith
  apply no_flow_of_moment h₂ ha'.le e hp (profile_measurable m t a) (profile_dominates m ht a)
  intro h
  have hi := (profile_moment_iff hN (tilted_finite hN hm' hb hd).1 ht h₂ ha').mpr h
  exact hab.not_gt ((initial_admissible hN hm hb hd ha ha' ht).mp
    ((tilted_admissible hm' hb hd).mp hi))

/-- The same small divergence-free drift works at every particle count.
The joint data can approach the uniform product in both total entropy and
L¹ even though no probability solution satisfies the weak equation. -/
theorem small_joint_counterexample (hm : 2 < m) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    {q ε : ℝ} (hq : 0 < q) (hq' : 2 * q < m) (hε : 0 < ε) :
    ∃ (F : Cell (m+1) → E) (p : ∀ N, State N m → ℝ),
      BoundedDivergence F 0 e ∧ eLpNorm F (ENNReal.ofReal q) (torusVolume (m+1)) <
        ENNReal.ofReal ε ∧
      Tendsto (fun N => absoluteKL (base N m) (p N)) atTop (𝓝 0) ∧
      Tendsto (fun N => eLpNorm (p N - fun _ => (1 : ℝ)) 1 (base N m)) atTop (𝓝 0) ∧
      ∀ N, 0 < N → Measurable (p N) ∧ ExchangeableDensity (torusVolume (m+1)) (p N) ∧
        FiniteEntropyDensity (base N m) (p N) ∧ ¬ Lifted (p N) ∧
        ∀ κ, Parallel κ → NoFlow e F κ (p N) := by
  obtain ⟨a,b,ha,ha',haq,hb,hb',hab⟩ := exponents hm hq hq'
  have hm' : 0 < m := by omega
  have hb₀ : 0 ≤ b := by linarith
  obtain ⟨t,ht,hsmall⟩ := small hm' e.orthonormal hq haq hε
  refine ⟨field e (profile t a),fun N => tilted N m b,profile_divergence hm' ha' e.orthonormal t,
    hsmall,tilted_total hm' hb₀ hb',tilted_distance hm' hb₀ hb',fun N hN => ?_⟩
  exact ⟨randomLabel_measurable N (modulated_measurable (density_measurable m b)),
    tilted_symmetric _ _ _,(tilted_finite hN hm' hb₀ hb').1,tilted_not_lifted hN hm' hb₀ hb',
    fun _ hp => tilted_no_flow hN hm hb₀ hb' (by linarith : 0 ≤ a) ha' ht hab.le e hp⟩

end

end Shear

end JabinWang
