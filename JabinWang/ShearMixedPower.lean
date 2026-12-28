import JabinWang.ShearMixedCriterion
import JabinWang.ShearTiltedThreshold

/-!
# The heat and form thresholds for perturbed power shears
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

variable {V : Fin (m+1) → Cell (m+1) → ℝ} {G : ℕ → Cell (m+1) → E}

variable {a b : ℝ}

/-- A form-bounded background cannot hide a failure of the form
estimate for the speed. -/
theorem Perturbation.form_iff (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (h : Perturbation g H e f A) :
    FormMultiplier (fun x => ‖(field e g + H) x‖) ↔ FormMultiplier g := by
  rw [formMultiplier_norm_iff e h.divergence,
    formComponents_add_iff ((formMultiplier_norm_iff e (h.background e)).mp h.form),
    field_form_components e.orthonormal h.measurable]

theorem transverse_power_criterion (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hp : FiniteEntropyDensity (base N m) p)
    (hu : Controlled g a) (hl : Dominates g a) (ha : 2 < a) (hm : a < m) :
    let F := field e g + H
    (¬ FormMultiplier (fun x => ‖F x‖)) ∧
    ((∃ ρ w, Theorem1Solution p ρ w e F f κ θ σ T) ↔ InitialMoment p (a-2)) ∧
    ((∃ ρ, EntropySolution ρ e F f κ σ T ∧ ρ 0 =ᵐ[base N m] p) ↔ InitialMoment p (a-2)) := by
  have hm' : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have hi := admissible_moment_iff hN hp (h.speed e) hu hl ha hm
  obtain ⟨h₁,h₂⟩ := transverse_criterion hN hT hθ hle e hk hd hK h hp
  exact ⟨fun hb => ha.not_ge ((form_iff hm' h.measurable hu hl).mp
    ((h.form_iff e).mp hb)).2,h₁.trans hi,h₂.trans hi⟩

theorem transverse_tilted (hN : 0 < N) (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (ha : 0 ≤ a) (ha' : a < m) (ht : 0 < t)
    (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hdiv : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation (profile t a) H e f A) :
    let p := tilted N m b
    let F := field e (profile t a) + H
    ((∃ ρ w, Theorem1Solution p ρ w e F f κ θ σ T) ↔ a + b < (m : ℝ) + 2) ∧
    ((∃ ρ, EntropySolution ρ e F f κ σ T ∧ ρ 0 =ᵐ[base N m] p) ↔ a + b < (m : ℝ) + 2) := by
  have hm' : 0 < m := by omega
  have hi := initial_admissible hN hm hb hd ha ha' ht
  have he := (tilted_admissible (N := N) (g := profile t a) hm' hb hd).trans hi
  obtain ⟨h₁,h₂⟩ := transverse_criterion hN hT hθ hle e hk hdiv hK h (tilted_finite hN hm' hb hd).1
  exact ⟨h₁.trans he,h₂.trans he⟩

end Shear

end

end JabinWang
