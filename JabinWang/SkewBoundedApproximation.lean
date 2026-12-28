import JabinWang.SkewRegularApproximation
import JabinWang.Theorem1SkewForm

/-!
# Ordinary bounded approximations of the particle equation
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

variable {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {κ : KernelDistribution d}
    {G : ℕ → Cell d → E} {U : Ultrafilter ℕ} {δ : ℝ}
    {q : ℕ → Population N d T} {B : ℕ → Potential d}
    {ρ : ℝ → Config N d → ℝ} {r : ℕ → ℝ → Config N d → ℝ}
    {w : Fin N → SpaceTime N d → E} {y : ℕ → Fin N → SpaceTime N d → E}

/-- Each approximating law solves the original problem for a bounded
field with the prescribed divergence. In the limit we retain the two
currents separately and the total regular action as well. -/
structure BoundedApproximation (U : Ultrafilter ℕ) (A : Potential d) (p : Config N d → ℝ)
    (r : ℕ → ℝ → Config N d → ℝ) (ρ : ℝ → Config N d → ℝ)
    (y : ℕ → Fin N → SpaceTime N d → E) (w : Fin N → SpaceTime N d → E)
    (e : Fin d → E) (G : ℕ → Cell d → E) (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σ τ T : ℝ) : Prop where
  cofinal : (U : Filter ℕ) ≤ atTop
  fields : UniformFormApproximation F f e G
  bounded : ∀ n, MemLp (G n + A.velocity e n) ⊤ (torusVolume d)
  divergence : ∀ n, BoundedDivergence (G n + A.velocity e n) f e
  split : ∀ n, MomentSolution (A.mollified n) p (r n) (y n) e (G n) f κ σ τ T
  ordinary : ∀ n, Theorem1Solution p (r n) (y n) e (G n + A.velocity e n) f κ σ τ T
  solution : MomentSolution A p ρ w e F f κ σ τ T
  convergence : WeakLimit U r ρ y w A.mollified A G F e κ τ T
  total : ∀ φ, MovingConfiguration φ →
    Tendsto (fun n => ∫ z, regularParticleTest e (G n + A.velocity e n) τ φ z
        ∂particleLaw (base N d) (r n) T) U
      (𝓝 ((∫ z, regularParticleTest e F τ φ z ∂particleLaw (base N d) ρ T) +
        current A w e φ T))

/-- Density, weak gradient and all terms of the limiting equation arise
from bounded external fields. No bound on the norms of the regularized
velocities independent of the approximation index is used. -/
theorem bounded_approximation (A : Potential d) (hU : (U : Filter ℕ) ≤ atTop)
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖)) {p : Config N d → ℝ}
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ G r ρ y w, BoundedApproximation U A p r ρ y w e G F f κ σ τ T := by
  obtain ⟨P,hp⟩ := Initial.of_ae hn hm h₀
  obtain ⟨G,hg⟩ := hF.uniform_approximation e.orthonormal hb
  obtain ⟨r,ρ,y,w,hr,h,hl⟩ := A.mollified_approximation.select hU
    hN hT hσ hle e hg hk hd hF hb hp
  have hτ := hσ.trans_le hle
  have ht (n) := (A.velocity_represents e.orthonormal n).add_divergence (hg.divergence n)
  refine ⟨G,r,ρ,y,w,hU,hg,
    fun n => (approximation_top e hg n).add (A.velocity_bounded e.orthonormal n),
    ht,hr,?_,h,hl,fun _ hφ => hl.regularized hT hτ e hk hd hg hr hφ⟩
  intro n
  have ho := (hr n).ordinary hN hT hτ e hk hd (hg.divergence n)
    (A.velocity_represents e.orthonormal n) (A.velocity_absolute e n)
  exact ho.toProposition1Solution.original.theorem1 hN hT hσ hle e hk hd (ht n) ho.current

end Skew

end

end JabinWang
