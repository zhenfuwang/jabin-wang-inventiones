import JabinWang.ShearProjectedTransport
import JabinWang.ShearUniversalCost

/-!
# The existence criterion depends only on the active coordinates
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


variable {a b δ r L : ℝ}

variable {d : ℕ} {ι : Fin m ↪ Fin d} {ν ξ : Measure (Cell d)}

open EntropyTests

theorem projected_admissible_iff {p : State N d → ℝ} (hm : 1 < m) (ι : Fin m ↪ Fin d)
    (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hp : FiniteEntropyDensity (base N d) p) :
    Admissible p (g ∘ coordinates ι) 1 1 ↔ ∀ i : Fin N,
      Integrable (fun x => p x * Green.cost g (coordinates ι (observe i x))) (base N d) := by
  apply forall_congr'
  intro i
  haveI := site_probability hp.nonneg hp.mass i
  obtain ⟨hf,ha,ht⟩ := unit_transport hp i
  exact (projected_cost_iff ι ht hm one_pos zero_le_one zero_le_one ha
    (site_absolute i p) hg hi).trans
      (site_integrable_iff hp i ((Green.cost_measurable hi).comp
        (coordinates ι).continuous.measurable))

/-- Adding inactive coordinates preserves the exponential moment
criterion in both directions, even though it changes the Green kernel. -/
theorem exponential_coordinates (hm : 1 < m) (ι : Fin m ↪ Fin d) (hg : Speed g) :
    ExponentialCost (g ∘ coordinates ι) ↔ ExponentialCost g := by
  have hc := Green.cost_measurable hg.integrable
  have hf := coordinates_preserving ι
  rw [exponential_admissible_iff (by decide : 0 < 1) (hg.coordinates ι)]
  constructor
  · intro h
    let i : Fin 1 := 0
    have hp := hf.comp (observe_preserving d i)
    have hn := fun x => Green.cost_nonneg g (coordinates ι (observe i x))
    have hv := hp.integrable_comp_of_integrable (Green.cost_integrable hm hg.integrable)
    have he := (exponential_iff (hc.comp hp.measurable) hn hv).mpr
      (fun p hu => (projected_admissible_iff hm ι hg.measurable hg.integrable hu).mp (h p hu) i)
    obtain ⟨t,ht,hi⟩ := he
    exact ⟨t,ht,(hp.integrable_comp
      (show Measurable (fun x => exp (t * Green.cost g x)) from
        (measurable_const.mul hc).exp).aestronglyMeasurable).mp hi⟩
  intro h p hp
  refine (projected_admissible_iff hm ι hg.measurable hg.integrable hp).mpr fun i => ?_
  have hu := hf.comp (observe_preserving d i)
  exact (HasExponentialMoment.transfer h hu).integrable (hc.comp hu.measurable)
    (fun _ => Green.cost_nonneg _ _) hp

end Shear

end

end JabinWang
