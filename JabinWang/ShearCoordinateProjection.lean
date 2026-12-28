import JabinWang.ShearFormProjection
import JabinWang.ShearTransverseEnvelope

/-!
# Projection of smooth periodic tests onto a coordinate subspace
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

def coordinates (ι : Fin m ↪ Fin d) : Cell d →L[ℝ] Cell m :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (ι j)

theorem coordinates_apply (ι : Fin m ↪ Fin d) (x : Cell d) : coordinates ι x = x ∘ ι := rfl

theorem coordinates_preserving (ι : Fin m ↪ Fin d) :
    MeasurePreserving (coordinates ι) (torusVolume d) (torusVolume m) := by
  letI : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ico]; simp⟩
  rw [torusVolume,torusVolume,volume_pi,volume_pi,Measure.restrict_pi_pi,Measure.restrict_pi_pi]
  exact measurePreserving_projection (volume.restrict (Ico (0 : ℝ) 1)) ι

theorem Speed.coordinates (h : Speed g) (ι : Fin m ↪ Fin d) :
    Speed (g ∘ Shear.coordinates ι) :=
  ⟨h.measurable.comp (coordinates_preserving ι).measurable,
    fun z x => h.periodic (z ∘ ι) (Shear.coordinates ι x),
    (coordinates_preserving ι).integrable_comp_of_integrable h.integrable⟩

theorem coordinates_test (hu : PeriodicTest u) (ι : Fin m ↪ Fin d) :
    PeriodicTest (u ∘ coordinates ι) :=
  ⟨hu.1.comp (coordinates ι).contDiff,fun z x => hu.2 (z ∘ ι) (coordinates ι x)⟩

theorem coordinates_partial (hu : PeriodicTest u) (ι : Fin m ↪ Fin d) (i : Fin d) (x : Cell d) :
    cellPartial i (u ∘ coordinates ι) x =
      fderiv ℝ u (coordinates ι x) (coordinates ι (Pi.single i 1)) :=
  DFunLike.congr_fun (((hu.1.differentiable (by simp) _).hasFDerivAt.comp x
    (coordinates ι).hasFDerivAt).fderiv) _

theorem coordinates_hit (hu : PeriodicTest u) (ι : Fin m ↪ Fin d) (j : Fin m) :
    cellPartial (ι j) (u ∘ coordinates ι) = cellPartial j u ∘ coordinates ι := by
  have he : coordinates ι (Pi.single (ι j) 1) = Pi.single j 1 := by
    ext i
    simp [coordinates_apply,Pi.single_apply]
  funext x
  rw [coordinates_partial hu,he]
  rfl

theorem coordinates_miss (hu : PeriodicTest u) {i : Fin d} (hi : i ∉ range ι) :
    cellPartial i (u ∘ coordinates ι) = 0 := by
  have he : coordinates ι (Pi.single i 1) = 0 := by
    ext j
    have hn : ι j ≠ i := fun h => hi ⟨j,h⟩
    simp [coordinates_apply,hn]
  funext x
  rw [coordinates_partial hu,he,map_zero]
  rfl

theorem coordinates_slope (hu : PeriodicTest u) (ι : Fin m ↪ Fin d) (x : Cell d) :
    Green.slope (u ∘ coordinates ι) x = Green.slope u (coordinates ι x) := by
  symm
  refine Fintype.sum_of_injective ι ι.injective _ _ (fun i hi => ?_) fun j => ?_
  · simp [coordinates_miss hu hi]
  rw [coordinates_hit hu]
  rfl

theorem coordinates_lap (hu : PeriodicTest u) (ι : Fin m ↪ Fin d) (x : Cell d) :
    lap (u ∘ coordinates ι) x = lap u (coordinates ι x) := by
  symm
  refine Fintype.sum_of_injective ι ι.injective _ _ (fun i hi => ?_) fun j => ?_
  · simp [coordinates_miss hu hi,cellPartial]
  rw [coordinates_hit hu,coordinates_hit (hu.partial j)]
  rfl

end Shear

end

end JabinWang
