import JabinWang.SkewCriticalEquation
import JabinWang.SkewMoment
import JabinWang.CriticalCompact

/-!
# Solutions and their weak approximations with a common moment estimate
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

/-- Output of the compactness construction before the selection of
every time slice. The same moment coefficient works for all systems
with the same entropy production. -/
structure CompactOutput (A : Potential d) (P : Initial N d) (ρ : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (σ T : ℝ) : Prop
    extends Solution A ρ w e F f κ σ T where
  prescribed : ρ 0 = P.p
  shifted : ShiftedControl P.p ρ T (currentCoefficient N κ f σ T)
  symmetric : ExchangeableDensity (torusVolume d) P.p → ExchangeableOn ρ T

/-- The approximating solutions are chosen together, before testing
against any particular observable or moving test. -/
theorem Potential.Approximation.compact (hb : A.Approximation B)
    (ha : UniformFormApproximation F f e G) (hU : (U : Filter ℕ) ≤ atTop)
    (hT : 0 ≤ T) (hσ : 0 < σ) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (P : Initial N d) :
    ∃ r ρ y w, (∀ n, CompactOutput (B n) P (r n) (y n) e (G n) f κ σ T) ∧
      CompactOutput A P ρ w e F f κ σ T ∧ WeakLimit U r ρ y w B A G F e κ σ T := by
  obtain ⟨W,Y,hs,hb'⟩ := kernel_split_divergence hk hd
  let L := fun n => (⟨σ,hσ,e,he,G n,f,ha.multiplier n,ha.divergence n,κ,W,Y,_,hs⟩ : System d E)
  have hδ := currentCoefficient_pos N κ f hσ T
  have hK := (L 0).current_envelope hb' N T
  obtain ⟨q,v,heq,hc,hv,hx,hl,hg,hy⟩ := Potential.moment_cluster (L 0) P B U hT L
    (fun _ => rfl) hK
  obtain ⟨hu,hw⟩ := A.critical_equation (L 0) P ha hF rfl hT hδ hl hU
    (fun n => (heq n).compact_equation) (fun n => ⟨(heq n).finite,(heq n).gradient⟩)
    hc hv.finite hv.gradient hb hg
  refine ⟨fun n => density P (q n),density P v,fun n => (L 0).vector (q n),(L 0).vector v,
    fun n => ⟨(heq n).solution,density_initial _ _,MomentControl.shifted (hc n) hT hδ,hy n⟩,
    ⟨⟨hv.probability,hu,(L 0).distribution_gradient P hv.gradient,
      ae_of_all _ fun _ i => ((L 0).vector_measurable v i).aestronglyMeasurable,
      hv.dissipation⟩,density_initial _ _,MomentControl.shifted (hl.moment_control hc) hT hδ,hx⟩,
    hw⟩

theorem exists_compact_of_form_bound (A : Potential d) (hT : 0 ≤ T) (hσ : 0 < σ)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FormMultiplier (fun x => ‖F x‖)) (P : Initial N d) :
    ∃ ρ w, CompactOutput A P ρ w e F f κ σ T := by
  obtain ⟨G,ha⟩ := hF.uniform_approximation he hb
  obtain ⟨_,ρ,_,w,_,h,_⟩ := A.constant.compact ha (Ultrafilter.of_le atTop)
    hT hσ he hk hd hF P
  exact ⟨ρ,w,h⟩

end Skew

end

end JabinWang
