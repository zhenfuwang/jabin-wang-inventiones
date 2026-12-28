import JabinWang.SkewRegroup
import JabinWang.SkewResult
import JabinWang.GradientProjection

/-!
# Dependence of particle solutions only on the represented drift
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G : ℝ} {p : Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A A' : Potential d} {D : Cell d → E} {φ ψ : SpaceTime N d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

theorem Potential.diff_zero (A : Potential d) : A.diff 0 = A := by
  have hc : (0 : Potential d).coeff = 0 := rfl
  have hs : (0 : Potential d).size = 0 := rfl
  cases A
  simp [Potential.diff,hc,hs]

theorem Represents.ordinary_solution (h : Represents A D e) (hq : GradientSlab q w e T)
    (hd : ParticleCurrent q D T) (F : Cell d → E) :
    Solution A q w e F f κ τ T ↔ CompactEntropySolution q w e (F + D) f κ τ T := by
  have hu : Represents (A.diff 0) D e := A.diff_zero.symm ▸ h
  exact (hu.solution_iff hq hd F).trans zero_solution_iff

theorem Represents.ordinary_equationAt (h : Represents A D e) (hq : GradientSlab q w e T)
    (hd : ParticleCurrent q D T) (F : Cell d → E) :
    EquationAt A q w e F κ τ T ↔ ParticleEquationAt q q e (F + D) κ τ T := by
  have hu : Represents (A.diff 0) D e := A.diff_zero.symm ▸ h
  exact (hu.equationAt_iff hq hd F).trans zero_equationAt_iff

theorem Solution.gradientSlab (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (h₀ : absoluteKL (base N d) (q 0) ≠ ⊤)
    (h : Solution A q w e F f κ τ T) : GradientSlab q w e T := by
  obtain ⟨p,hp,hn,hm⟩ := h.toProbabilityData.version
  have ha := (h.congr hp).prepare hT hτ e.orthonormal hk hd hF
    (hp.initial_absolute.symm.trans_ne h₀) hn (fun s _ => hm s)
  exact GradientSlab.of_distribution e h.toProbabilityData
    (ha.fisher.congr_density (hp.on_prefix le_rfl).symm) h.gradient

namespace SameDrift

theorem current_eq (h : SameDrift A A') (hq : GradientSlab q w e T) (hφ : MovingConfiguration φ) :
    current A w e φ T = current A' w e φ T := by
  have hi : ParticleCurrent q (0 : Cell d → E) T := fun _ => integrable_zero _ _ _
  have hu := ((h.zero e).drift_integral hq hi hφ 0).2
  rw [diff_current A A' hq hφ] at hu
  apply sub_eq_zero.mp
  rw [← hu]
  simp [Existence.driftChange,Existence.componentChange]

theorem equationAt_iff (h : SameDrift A A') (hq : GradientSlab q w e T) :
    EquationAt A q w e F κ τ T ↔ EquationAt A' q w e F κ τ T := by
  have hi : ParticleCurrent q (0 : Cell d → E) T := fun _ => integrable_zero _ _ _
  simpa only [add_zero] using (h.zero e).equationAt_iff (κ := κ) (τ := τ) hq hi F

theorem solution_iff (h : SameDrift A A') (hq : GradientSlab q w e T) :
    Solution A q w e F f κ τ T ↔ Solution A' q w e F f κ τ T := by
  have hi : ParticleCurrent q (0 : Cell d → E) T := fun _ => integrable_zero _ _ _
  simpa only [add_zero] using (h.zero e).solution_iff (κ := κ) (τ := τ) (f := f) hq hi F

/-- Finite initial entropy suffices to transfer the equation in either
direction, even for an input with exceptional time slices. -/
theorem entropy_iff (h : SameDrift A A') (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (h₀ : absoluteKL (base N d) (q 0) ≠ ⊤) :
    EntropySolution A q e F f κ τ T ↔ EntropySolution A' q e F f κ τ T := by
  refine exists_congr fun w => ⟨fun hu => ?_,fun hu => ?_⟩
  · exact (h.solution_iff (hu.gradientSlab hT hτ e hk hd hF h₀)).mp hu
  exact (h.solution_iff (hu.gradientSlab hT hτ e hk hd hF h₀)).mpr hu

end SameDrift

end Skew

end

end JabinWang
