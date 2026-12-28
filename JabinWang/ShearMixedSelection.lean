import JabinWang.ShearMixedCompact
import JabinWang.Theorem1FromForms

/-!
# A closed particle law and all Theorem 1 comparisons for the perturbed shear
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

open Existence (System Population PopulationLimit Initial Test law region truncate
  truncate_measurable truncate_top density_initial density_law dx dx_moving moving_top
  MomentControl Gradient driftChange componentChange)

variable {P : Initial N (m+1)} {v : Population N (m+1) T}
  {φ : Slab N m → ℝ} {q : ℕ → Population N (m+1) T} {L : Ultrafilter ℕ}
  {δ : ℝ}

/-- The compact equation alone supplies the longitudinal current once
the background current is known. The shifted estimate gives the latter
even when the background is only form bounded. -/
theorem mixed_selection (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (hg : Speed g) (hh : BoundedDivergence H f e) (hH : TransverseField H e C)
    (hb : FormMultiplier (fun x => ‖H x‖))
    (ha : UniformFormApproximation H f e G) (ht : ∀ n, TransverseField (G n) e A)
    (hp : FiniteEntropyDensity (base N m) p) (hi : Admissible p g 1 1) :
    ∃ ρ w, Theorem1Solution p ρ w e (field e g + H) f κ θ σ T ∧
      ShiftedControl p ρ T (currentCoefficient N κ f σ T) := by
  have h₀ := (absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite
  obtain ⟨P,he⟩ := Initial.of_ae hp.nonneg hp.mass h₀
  have hσ := hθ.trans_le hle
  have hF := mixed_divergence e.orthonormal hg hh
  obtain ⟨q,w,hq,hw,hu,hx⟩ :=
    mixed_compact hT hσ e.orthonormal hk hd hK hg hh ha ht P (hi.congr he)
  have hq0 : absoluteKL (base N m) (q 0) ≠ ⊤ := by rw [hq]; exact P.finite
  obtain ⟨ρ,hv,hρ,D,htr⟩ := hw.selection hN hT hσ e hk hd hF hq0
  have hinit : ρ 0 =ᵐ[base N m] p := by
    have hz := hv.initial.symm
    rw [hq] at hz
    exact hz.trans he.symm
  have hρ0 := hv.initial_absolute.symm.trans_ne hq0
  have hv' : ParticleVersion ρ ρ T :=
    ⟨hρ.measurable,hρ.measurable,ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩
  have ht' := hv.closed htr
  have hu' := hu.congr he.symm (hv.law le_rfl)
  have hc := (transverse_current_iff e.orthonormal hH hK hp hρ.toProbabilityData hρ.equation
    hinit hσ hT hg.measurable hg.integrable (hu'.current hh.measurable hb)).mpr hi
  refine ⟨ρ,w,Proposition1Solution.theorem1 hN hT hθ hle e hk hd hF ?_ hc,hu'⟩
  refine hρ.proposition1 hN hT hθ hle e hk hd hF h₀ hinit
    (fun hs _ hst => htr.exchangeable (hx (hs.congr he)) hst) ⟨D,ht'⟩
    (hρ.jointLimit_of_current hT hσ e hk hd hF hρ0 hv' ht' hc) ?_
  exact fun _ hs => hρ.equation_at hT hσ e hk hd hF.measurable hρ0 hv' ht' hs
    (fun i => (hc i).mono_measure (particleLaw_mono _ _ hs.2))

end Shear

end

end JabinWang
