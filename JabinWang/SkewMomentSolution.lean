import JabinWang.SkewCriticalCompact
import JabinWang.SkewBounds
import JabinWang.Proposition1FormBound

/-!
# Time representatives and moments in a converging family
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

/-- Simultaneous estimates (9), (10) and bounds for all spatial
observables satisfying a quadratic form estimate. -/
structure MomentSolution (A : Potential d) (p : Config N d → ℝ) (ρ : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (σ τ T : ℝ) : Prop
    extends Proposition1Solution A p ρ w e F f κ σ τ T where
  shifted : ShiftedControl p ρ T (currentCoefficient N κ f τ T)

theorem CompactOutput.select (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖))
    (h : CompactOutput A P ρ w e F f κ τ T) {p : Config N d → ℝ} (hp : p =ᵐ[base N d] P.p) :
    ∃ q, ParticleVersion ρ q T ∧ MomentSolution A p q w e F f κ σ τ T := by
  have hτ := hσ.trans_le hle
  have hi : absoluteKL (base N d) (ρ 0) ≠ ⊤ := by rw [h.prescribed]; exact P.finite
  obtain ⟨q,hq⟩ := h.toSolution.selection hN hT hτ e hk hd hF hi
  have hw := h.shifted.congr hp.symm (hq.version.law le_rfl)
  have hp' : ρ 0 =ᵐ[base N d] p := by rw [h.prescribed]; exact hp.symm
  have hc := hq.constructed hN hT hτ e hk hd hF hp'
    (fun hs => h.symmetric (hs.congr hp)) (hw.current hF.measurable hb)
  exact ⟨q,hq.version,hc.proposition1 hN hσ hle e hk hd hF,hw⟩

/-- The same representatives give both the closed equations and weak
convergence. The origin and terminal time require no new moment bound. -/
theorem Potential.Approximation.select (ha : A.Approximation B)
    (hU : (U : Filter ℕ) ≤ atTop)
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hg : UniformFormApproximation F f e G)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖))
    {p : Config N d → ℝ} (hp : p =ᵐ[base N d] P.p) :
    ∃ r ρ y w, (∀ n, MomentSolution (B n) p (r n) (y n) e (G n) f κ σ τ T) ∧
      MomentSolution A p ρ w e F f κ σ τ T ∧ WeakLimit U r ρ y w B A G F e κ τ T := by
  obtain ⟨r,ρ,y,w,hr,h,hl⟩ := ha.compact hg hU hT.le (hσ.trans_le hle)
    e.orthonormal hk hd hF P
  choose r' hv hu using fun n => (hr n).select hN hT hσ hle e hk hd (hg.divergence n)
    ((hg.multiplier n).norm e (hg.divergence n).measurable).formMultiplier hp
  obtain ⟨q,hw,hq⟩ := h.select hN hT hσ hle e hk hd hF hb hp
  exact ⟨r',q,y,w,hu,hq,hl.congr (fun n => (hv n).law le_rfl) (hw.law le_rfl)⟩

end Skew

end

end JabinWang
