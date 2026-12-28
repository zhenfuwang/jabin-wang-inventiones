import JabinWang.ShearSiteCriterion
import JabinWang.ShearJointFailure

/-!
# Small joint obstructions stable under bounded transverse motion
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

variable {a b r δ : ℝ}

theorem tilted_transverse_failure (hN : 0 < N) (hm : 2 < m)
    (hb : 0 ≤ b) (hd : b < m) (ha : a < m) (hab : (m:ℝ) + 2 ≤ a + b)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hF : StronglyMeasurable F)
    (ht : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hs : SiteBound F (power a)) : NoFlow e F κ (tilted N m b) := by
  have hm' : 0 < m := by omega
  have h₂ : 2 < a := by linarith
  apply hs.no_flow h₂ ha.le e hF ht hk
  intro hi
  have hu := (profile_moment_iff hN (tilted_finite hN hm' hb hd).1 one_pos h₂ ha).mpr hi
  exact hab.not_gt ((initial_admissible hN hm hb hd (by linarith : 0 ≤ a) ha one_pos).mp
    ((tilted_admissible hm' hb hd).mp hu))

theorem tilted_bounded_failure (hN : 0 < N) (hm : 2 < m)
    (hb : 0 ≤ b) (hd : b < m) (ha : a < m) (hab : (m:ℝ) + 2 ≤ a + b)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (ht : 0 < t)
    (hh : StronglyMeasurable H) (hu : MemLp H ⊤ (torusVolume (m+1)))
    (hk : TransverseKernel κ K B) :
    NoFlow e (field e (profile t a) + H) κ (tilted N m b) := by
  obtain ⟨D,hD,_⟩ := TransverseField.of_top e.orthonormal hu
  have hf := (profile_divergence (by omega) ha e.orthonormal t).measurable
  exact tilted_transverse_failure hN hm hb hd ha hab e (hf.add hh)
    (hD.add_shear e.orthonormal _) hk
    ((SiteBound.of_top e.orthonormal hu _).dominates (profile_dominates _ ht _))

/-- The shear and initial family are fixed before the choice of a
bounded background, transverse kernel, diffusivity or time horizon. -/
theorem small_stable_failure (hm : 2 < m) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    {q ε : ℝ} (hq : 0 < q) (hq' : 2 * q < m) (hε : 0 < ε) :
    ∃ (F : Cell (m+1) → E) (p : ∀ N, State N m → ℝ),
      BoundedDivergence F 0 e ∧ eLpNorm F (ENNReal.ofReal q) (torusVolume (m+1)) <
        ENNReal.ofReal ε ∧
      Tendsto (fun N => absoluteKL (base N m) (p N)) atTop (𝓝 0) ∧
      Tendsto (fun N => eLpNorm (p N - fun _ => (1 : ℝ)) 1 (base N m)) atTop (𝓝 0) ∧
      ∀ N, 0 < N → Measurable (p N) ∧ ExchangeableDensity (torusVolume (m+1)) (p N) ∧
        FiniteEntropyDensity (base N m) (p N) ∧ ¬ Lifted (p N) ∧
        ∀ H, StronglyMeasurable H → MemLp H ⊤ (torusVolume (m+1)) →
          ∀ κ K B, TransverseKernel κ K B → NoFlow e (F + H) κ (p N) := by
  obtain ⟨a,b,ha,ha',haq,hb,hb',hab⟩ := exponents hm hq hq'
  have hm' : 0 < m := by omega
  have hb₀ : 0 ≤ b := by linarith
  obtain ⟨t,ht,hsmall⟩ := small hm' e.orthonormal hq haq hε
  refine ⟨field e (profile t a),fun N => tilted N m b,profile_divergence hm' ha' e.orthonormal t,
    hsmall,tilted_total hm' hb₀ hb',tilted_distance hm' hb₀ hb',fun N hN => ?_⟩
  exact ⟨randomLabel_measurable N (modulated_measurable (density_measurable m b)),
    tilted_symmetric _ _ _,(tilted_finite hN hm' hb₀ hb').1,tilted_not_lifted hN hm' hb₀ hb',
    fun _ hh hu _ _ _ hk => tilted_bounded_failure hN hm hb₀ hb' ha' hab.le e ht hh hu hk⟩

end Shear

end

end JabinWang
