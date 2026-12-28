import JabinWang.SkewOrdinary
import JabinWang.SkewConstruction
import JabinWang.SkewTranslation

/-!
# Regrouping a velocity preserves the selected law and all prefix equations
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

variable {p₀ : Config N d → ℝ}

/-- The law and its original weak gradient require no reselection after
a redistribution between the matrix and function parts of the velocity. -/
theorem Constructed.regroup (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Constructed A p₀ q w e F f κ τ T)
    (hu : Represents (A.diff A') D e) (ha : AbsolutePotential (fun x => ‖D x‖)) :
    Constructed A' p₀ q w e (F + D) f κ τ T := by
  have hp := h.selected.prepared
  have hi := h.toSolution.auxiliary_current hT hτ e hk hd hF hp.initial
    hu.measurable hu.periodic hu.integrable ha
  have hs := (hu.solution_iff (hp.gradients le_rfl) hi F).mp h.toSolution
  have hg := hu.add_divergence hF
  have hh : Selected A' q q w e (F + D) f κ τ T :=
    ⟨h.selected.version,hs.prepare hT hτ e.orthonormal hk hd hg hp.initial h.nonneg h.mass,
      h.selected.traces⟩
  exact hh.constructed hN hT hτ e hk hd hg h.initial_law
    (fun hx => (ae_restrict_mem measurableSet_Icc).mono fun s hs => h.symmetric hx s hs)
    (fun i => (h.current i).add (hi i))

theorem Constructed.change_potential (h : Constructed A p₀ q w e F f κ τ T)
    (hu : SameDrift A A') : Constructed A' p₀ q w e F f κ τ T := by
  have hs := hu.selected h.selected
  exact ⟨⟨hs.prepared.solution,h.nonneg,h.mass,h.inequality,h.finiteAt⟩, hs,h.initial_law,
    h.symmetric,h.strong,h.current,h.limit,fun s hst =>
      (hu.equationAt_iff (h.selected.prepared.gradients hst.2)).mp (h.equation_at s hst)⟩

end Skew

end

end JabinWang
