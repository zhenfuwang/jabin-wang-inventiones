import JabinWang.ShearMixedEquation
import JabinWang.Proposition1FormBound

/-!
# Constructing the entropy solution under the initial heat criterion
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

theorem mixed_multiplier (he : Orthonormal ℝ e) (hg : Speed g)
    (ha : UniformFormApproximation H f e G) (n : ℕ) :
    FieldMultiplier (field e (truncate g n) + G n) e := by
  intro j
  have hu := (FieldMultiplier.of_top e (hg.bounded he n) j).add (ha.multiplier n j)
  rw [show fieldComponent (field e (truncate g n) + G n) e j =
    fieldComponent (field e (truncate g n)) e j + fieldComponent (G n) e j from
      funext fun x => inner_add_left _ _ _]
  exact hu

theorem mixed_divergence (he : Orthonormal ℝ e) (hg : Speed g) (hh : BoundedDivergence H f e) :
    BoundedDivergence (field e g + H) f e := by
  simpa only [zero_add] using (hg.divergence he).add hh

open Existence

/-- All approximating systems have the same entropy production.
Neither the common moment constant nor the initial criterion contains
the norm of a truncation. -/
theorem mixed_compact (hT : 0 < T) (hσ : 0 < σ) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (hg : Speed g) (hh : BoundedDivergence H f e) (ha : UniformFormApproximation H f e G)
    (ht : ∀ n, TransverseField (G n) e A) (P : Initial N (m+1)) (hi : Admissible P.p g 1 1) :
    ∃ (ρ : ℝ → State N m → ℝ) (w : Fin N → Slab N m → E),
      ρ 0 = P.p ∧ CompactEntropySolution ρ w e (field e g + H) f κ σ T ∧
      ShiftedControl P.p ρ T (currentCoefficient N κ f σ T) ∧
      (ExchangeableDensity (torusVolume (m+1)) P.p → ExchangeableOn ρ T) := by
  obtain ⟨W,Y,hs,hb⟩ := kernel_split_divergence hk hd
  let R : System (m+1) E := ⟨σ,hσ,e,he,G 0,f,ha.multiplier 0,ha.divergence 0,κ,W,Y,_,hs⟩
  let S := fun n => (⟨σ,hσ,e,he,field e (truncate g n) + G n,f,mixed_multiplier he hg ha n,
    mixed_divergence he (hg.cut n) (ha.divergence n),κ,W,Y,_,hs⟩ : System (m+1) E)
  have hδ := currentCoefficient_pos N κ f hσ T
  have hB := R.current_envelope hb N T
  obtain ⟨q,v,heq,hc,hv,hx,hl⟩ :=
    R.moment_cluster P (Ultrafilter.of atTop) hT.le S (fun _ => rfl) hB
  have ho := dominated_visits (q := q) hT hσ he hK hg ht hi
    (fun n => (heq n).probability) (fun n => (heq n).compact_equation)
  have hu := mixed_equation R ha hh hg.measurable rfl hT.le hδ hl (Ultrafilter.of_le _)
    (fun n => (heq n).compact_equation) (fun n => ⟨(heq n).finite,(heq n).gradient⟩)
    hc ho hv.finite hv.gradient
  exact ⟨Existence.density P v,R.vector v,density_initial _ _,
    ⟨hv.probability,hu,R.distribution_gradient P hv.gradient,
      ae_of_all _ fun _ i => (R.vector_measurable v i).aestronglyMeasurable,
      hv.dissipation⟩,MomentControl.shifted (hl.moment_control hc) hT.le hδ,hx⟩

end Shear

end

end JabinWang
