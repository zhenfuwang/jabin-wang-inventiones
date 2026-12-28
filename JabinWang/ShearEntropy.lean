import JabinWang.ShearResidual

/-!
# Entropy solutions with no uniformity assumption on the initial density
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff
open Existence (System Population Initial Test PopulationLimit law region
  dx dx_moving truncate truncate_measurable truncate_integrable truncate_top
  moving_top density_initial density_law)

noncomputable section

variable {m N : ℕ} {T σ θ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}
  {κ : KernelDistribution (m+1)}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}

variable {P : Initial N (m+1)} {v : Population N (m+1) T}
  {φ : Slab N m → ℝ} {q : ℕ → Population N (m+1) T} {L : Ultrafilter ℕ}

namespace Truncations

variable (A : Truncations e g κ σ)

theorem test_identity (P : Initial N (m+1)) (hv : v.FiniteCost)
    (hg : Existence.Gradient v) (u : Test N (m+1) T)
    (ha : Integrable (advection g u.val) (law v T))
    (hr : (A.system 0).residual P u v + (∫ z, advection g u.val z ∂law v T) = 0) :
    Integrable (regularParticleTest e (field e g) σ u.val) (law v T) ∧
    (∫ z, regularParticleTest e (field e g) σ u.val z ∂law v T) +
      particleInteraction (law v T) κ e u.val +
      (∫ x, P.p x * u.val (0,x) ∂base N m) = 0 := by
  have hz := A.regular_zero hv hg u.moving
  rw [A.residual_zero P hv hg] at hr
  have he : regularParticleTest e (field e g) σ u.val =
      fun z => regularParticleTest e 0 σ u.val z + advection g u.val z :=
    funext (regular_decomposition A.orthonormal _ _ _)
  rw [he,integral_add hz ha]
  refine ⟨hz.add ha,?_⟩
  have hperm {a b c d : ℝ} (h : a + (b + c) + d = 0) : b + d + c + a = 0 := by
    linarith only [h]
  exact hperm hr

theorem equation (hl : PopulationLimit L q v) (hL : (L : Filter ℕ) ≤ atTop)
    (he : ∀ n, (A.system n).Evolution P T (q n)) (hv : (A.system 0).Estimates P T v)
    (hi : Admissible P.p g σ T)
    (hq : ∀ n i, (law (q n) T).map (readSite i) = heatMeasure (site i P.p) σ T)
    (hp : ∀ i, (law v T).map (readSite i) = heatMeasure (site i P.p) σ T) :
    CompactParticleEquation (Existence.density P v) e (field e g) κ σ T := by
  dsimp only [CompactParticleEquation]
  intro φ hφ hc
  rw [density_law P v T,density_initial]
  have ha := (advection_integral hφ A.speed.measurable hi hp).1
  let u : Test N (m+1) T := ⟨φ,hφ,hc.terminal⟩
  exact A.test_identity P hv.finite hv.gradient u ha (A.residual_limit hl hL he hi hq u)

include A in
theorem entropy (P : Initial N (m+1)) (hT : 0 ≤ T) (hi : Admissible P.p g σ T) :
    ∃ (ρ : ℝ → State N m → ℝ) (w : Fin N → Slab N m → E),
      ρ 0 = P.p ∧ CompactEntropySolution ρ w e (field e g) 0 κ σ T ∧
      (ExchangeableDensity (torusVolume (m+1)) P.p → ExchangeableOn ρ T) := by
  obtain ⟨q,v,he,hv,hx,hl,hq,hp⟩ := A.cluster P hT (Ultrafilter.of atTop)
  have h := A.equation hl (Ultrafilter.of_le _) he hv hi hq hp
  exact ⟨Existence.density P v,(A.system 0).vector v,density_initial _ _,
    ⟨hv.probability,h,(A.system 0).distribution_gradient P hv.gradient,
      ae_of_all _ fun _ i => ((A.system 0).vector_measurable v i).aestronglyMeasurable,
      hv.dissipation⟩,hx⟩

end Truncations

/-- A measurable initial density is attained exactly at time zero.
The speed only needs to be integrable in the initial heat measure. -/
theorem entropy_of_admissible (hT : 0 ≤ T) (hσ : 0 < σ)
    (he : Orthonormal ℝ e) (hg : Speed g)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hm : Measurable p) (hn : ∀ᵐ x ∂base N m, 0 ≤ p x) (hp : (∫ x, p x ∂base N m) = 1)
    (hf : absoluteKL (base N m) p ≠ ⊤) (hi : Admissible p g σ T) :
    ∃ (ρ : ℝ → State N m → ℝ) (w : Fin N → Slab N m → E),
      ρ 0 = p ∧ CompactEntropySolution ρ w e (field e g) 0 κ σ T ∧
      (ExchangeableDensity (torusVolume (m+1)) p → ExchangeableOn ρ T) := by
  obtain ⟨W,U,hs⟩ := kernel_decomposition hk hd
  let A : Truncations e g κ σ := ⟨hσ,he,hg,ha,W,U,hs⟩
  exact A.entropy ⟨p,hm,hn,hp,hf⟩ hT hi

end

end Shear

end JabinWang
