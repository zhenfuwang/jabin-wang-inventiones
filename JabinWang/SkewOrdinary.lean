import JabinWang.SkewInvariantEstimate
import JabinWang.PotentialCurrent

/-!
# Current integrability and transfer for ordinary perturbations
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

/-- The current can be checked for an auxiliary field which is not
the ordinary drift in the given equation. -/
theorem Solution.auxiliary_current (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (h₀ : absoluteKL (base N d) (q 0) ≠ ⊤)
    (h : Solution A q w e F f κ τ T) (hm : StronglyMeasurable D)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic D (fun i => (a i : ℝ)))
    (hi : Integrable D (torusVolume d)) (ha : AbsolutePotential (fun x => ‖D x‖)) :
    ParticleCurrent q D T := by
  obtain ⟨p,hp',hn,h₁⟩ := h.toProbabilityData.version
  have hu := (h.congr hp').prepare hT hτ e.orthonormal hk hd hF
    (hp'.initial_absolute.symm.trans_ne h₀) hn (fun s _ => h₁ s)
  apply (hp'.current_iff le_rfl).mpr
  intro i
  have ht := hu.testing.integrable_potential hT.le e.orthonormal hu.fisher
    hm.norm.measurable hi.norm (fun a x => congrArg norm (hp a x)) ha i
  exact (integrable_norm_iff (hm.comp_measurable
    ((measurable_pi_apply i).comp measurable_snd)).aestronglyMeasurable).mp ht

/-- Transfer a function-valued component of the skew drift to the ordinary
velocity. No integrability against the unknown particle law is assumed. -/
theorem Represents.transfer (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (h₀ : absoluteKL (base N d) (q 0) ≠ ⊤)
    (h : Represents (A.diff A') D e) (ha : AbsolutePotential (fun x => ‖D x‖)) :
    Solution A q w e F f κ τ T ↔ Solution A' q w e (F + D) f κ τ T := by
  constructor
  · intro hu
    have hi := hu.auxiliary_current hT hτ e hk hd hF h₀ h.measurable h.periodic h.integrable ha
    exact (h.solution_iff (hu.gradientSlab hT hτ e hk hd hF h₀) hi F).mp hu
  intro hu
  have hg := h.add_divergence hF
  have hi := hu.auxiliary_current hT hτ e hk hd hg h₀ h.measurable h.periodic h.integrable ha
  exact (h.solution_iff (hu.gradientSlab hT hτ e hk hd hg h₀) hi F).mpr hu

theorem Represents.ordinary_entropy (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (h₀ : absoluteKL (base N d) (q 0) ≠ ⊤)
    (h : Represents A D e) (ha : AbsolutePotential (fun x => ‖D x‖)) :
    EntropySolution A q e F f κ τ T ↔ JabinWang.EntropySolution q e (F + D) f κ τ T := by
  have hu : Represents (A.diff 0) D e := A.diff_zero.symm ▸ h
  exact (exists_congr fun _ => hu.transfer hT hτ e hk hd hF h₀ ha).trans zero_entropy_iff

end Skew

end

end JabinWang
