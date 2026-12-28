import JabinWang.ShearSpeed
import JabinWang.Proposition1Existence

/-!
# Bounded shear equations with common production and transverse laws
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

/-- Keep the potentials of the singular interaction fixed while the
external speed is truncated. -/
structure Truncations (e : Fin (m+1) → E) (g : Cell m → ℝ)
    (κ : KernelDistribution (m+1)) (σ : ℝ) where
  positive : 0 < σ
  orthonormal : Orthonormal ℝ e
  speed : Speed g
  parallel : Parallel κ
  W : Fin (m+1) → Fin (m+1) → Cell (m+1) → ℝ
  U : Fin (m+1) → Cell (m+1) → ℝ
  split : KernelSplit κ W U (4 * kernelNorm κ)

namespace Truncations

variable (A : Truncations e g κ σ) (P : Initial N (m+1))

def system (n : ℕ) : System (m+1) E :=
  ⟨σ,A.positive,e,A.orthonormal,field e (truncate g n),0,
    FieldMultiplier.of_top e (A.speed.bounded A.orthonormal n),
    (A.speed.cut n).divergence A.orthonormal,κ,A.W,A.U,_,A.split⟩

theorem production (N : ℕ) (T : ℝ) (n : ℕ) :
    (A.system n).production N T = (A.system 0).production N T := rfl

theorem zero_field : (A.system 0).F = 0 := by
  change field e (truncate g 0) = 0
  rw [Existence.truncate_zero]
  funext x
  simp [field]

theorem projection (hT : 0 ≤ T) {v : Population N (m+1) T} {n : ℕ}
    (h : (A.system n).Evolution P T v) (i : Fin N) :
    (law v T).map (readSite i) = heatMeasure (site i P.p) σ T := by
  have he : CompactParticleEquation (Existence.density P v) e (field e (truncate g n)) κ σ T :=
    h.compact_equation
  have hs := spectrum hT A.orthonormal A.parallel h.probability he
  have hv := hs.visit_eq A.positive i
  rwa [visit,density_initial,density_law] at hv

/-- Simultaneously select the approximants and a limit. All their
occupation measures are known before the limiting equation is proved. -/
theorem cluster (hT : 0 ≤ T) (L : Ultrafilter ℕ) :
    ∃ (q : ℕ → Population N (m+1) T) (v : Population N (m+1) T),
      (∀ n, (A.system n).Evolution P T (q n)) ∧ (A.system 0).Estimates P T v ∧
      (ExchangeableDensity (torusVolume (m+1)) P.p → ExchangeableOn (Existence.density P v) T) ∧
      PopulationLimit L q v ∧
      (∀ n i, (law (q n) T).map (readSite i) = heatMeasure (site i P.p) σ T) ∧
      ∀ i, (law v T).map (readSite i) = heatMeasure (site i P.p) σ T := by
  obtain ⟨q,v,he,hv,hx,hl⟩ := (A.system 0).cluster P L hT A.system (A.production N T)
  have hm := fun n i => A.projection P hT (he n) i
  exact ⟨q,v,he,hv,hx,hl,hm,fun i =>
    hl.projection (readSite_continuous m i).measurable (fun n => hm n i)⟩

end Truncations

end

end Shear

end JabinWang
