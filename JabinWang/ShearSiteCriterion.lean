import JabinWang.ShearPowerTrace
import JabinWang.ShearMixedPower

/-!
# Probability solutions and obstructions without cancellation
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

theorem site_probability_iff (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hb : SiteBound (field e g + H) g)
    (hp : FiniteEntropyDensity (base N m) p) :
    (∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g + H) κ σ T ∧
      ρ 0 =ᵐ[base N m] p) ↔ Admissible p g 1 1 := by
  constructor
  · rintro ⟨ρ,hq,he,h₀⟩
    exact hb.necessary hT hσ e h.divergence.measurable
      (h.transverse.add_shear e.orthonormal g) hK h.measurable (h.speed e).integrable hp hq he h₀
  intro hi
  obtain ⟨ρ,w,hρ,_⟩ := transverse_existence hN hT hσ le_rfl e hk hd hK h hp hi
  exact ⟨ρ,hρ.toProbabilityData,hρ.equation,hρ.initial_law⟩

/-- If the full velocity bounds a power from below, failure of the
moment excludes all real diffusivities, even without the entropy
inequality. A matching upper bound on the shear gives the converse. -/
theorem transverse_no_flow_iff (hN : 0 < N) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hp : FiniteEntropyDensity (base N m) p)
    (ha : 2 < a) (hm : a < m) (hu : Controlled g a)
    (hb : SiteBound (field e g + H) (power a)) :
    NoFlow e (field e g + H) κ p ↔ ¬ InitialMoment p (a-2) := by
  refine ⟨fun hn hi => ?_,hb.no_flow ha hm.le e h.divergence.measurable
    (h.transverse.add_shear e.orthonormal g) hK⟩
  obtain ⟨ρ,w,hρ,_⟩ := transverse_existence hN one_pos one_pos le_rfl e hk hd hK h hp
    (admissible_of_moment hN hp h.measurable hu ha hm hi)
  exact hn 1 one_pos 1 ρ hρ.initial_law hρ.toProbabilityData hρ.equation

theorem inviscid_threshold (hN : 0 < N) (hm : 0 < m)
    (hb : 0 ≤ b) (hd : b < m) (hs : SiteBound F (power a))
    (hT : 0 < T) (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hF : StronglyMeasurable F)
    (ht : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hq : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ 0 T)
    (h₀ : ρ 0 =ᵐ[base N m] initial N m b) : a + b < (m:ℝ) + 1 := by
  rcases le_or_gt a 1 with ha|ha
  · linarith
  have hi := (hs.inviscid ha hm hT e hF ht hk hq h).congr h₀
  have hx := (initial_moment hN hm (sub_nonneg.mpr ha.le) hb hd).mp hi
  linarith

end Shear

end

end JabinWang
