import JabinWang.ShearUniversalNonform

/-!
# Stability of the exponential criterion under sums and measurable domination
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

variable {J : Type*} [Fintype J] {v : J → Cell m → ℝ}

theorem exponential_sum_bound (hg : Speed g) (hv : ∀ j, Speed (v j))
    (hc : ∀ j, ExponentialCost (v j))
    (hb : ∀ᵐ x ∂torusVolume m, |g x| ≤ C * (1 + ∑ j, |v j x|)) :
    ExponentialCost g := by
  refine (exponential_admissible_iff (N := 1) one_pos hg).mpr fun p hp i => ?_
  obtain ⟨hf,ha,_⟩ := unit_transport hp i
  have hi := integrable_finset_sum Finset.univ fun j _ =>
    ((hc j).admissible one_pos (hv j) hp i).abs
  exact (((integrable_const (1:ℝ)).add hi).const_mul C).mono'
    hg.measurable.aestronglyMeasurable (ha.ae_le hb)

theorem ExponentialCost.dominated (h : ExponentialCost g) (hg : Speed g) (hu : Speed u)
    (hb : ∀ᵐ x ∂torusVolume m, |u x| ≤ C * (1 + |g x|)) :
    ExponentialCost u := by
  apply exponential_sum_bound (v := fun _ : Unit => g) (C := C) hu (fun _ => hg) (fun _ => h)
  simpa using hb

theorem ExponentialCost.add (h : ExponentialCost g) (k : ExponentialCost u)
    (hg : Speed g) (hu : Speed u) : ExponentialCost (g + u) := by
  have hs : Speed (g + u) :=
    ⟨hg.measurable.add hu.measurable,fun z => (hg.periodic z).add (hu.periodic z),
      hg.integrable.add hu.integrable⟩
  exact (exponential_admissible_iff (N := 1) one_pos hs).mpr fun p hp i =>
    (h.admissible one_pos hg hp i).add (k.admissible one_pos hu hp i)

variable {n : J → ℕ} {w₀ : ∀ j, Cell (n j) → ℝ}

/-- A finite collection of low-dimensional singularities may involve
overlapping sets of coordinates. No independence is required. -/
theorem exponential_planar_sum (hg : Speed g) (ι : ∀ j, Fin (n j) ↪ Fin m)
    (hn : ∀ j, n j ≤ 2) (hv : ∀ j, Speed (w₀ j))
    (hb : ∀ᵐ x ∂torusVolume m, |g x| ≤ C * (1 + ∑ j, |w₀ j (coordinates (ι j) x)|)) :
    ExponentialCost g :=
  exponential_sum_bound hg (fun j => (hv j).coordinates (ι j))
    (fun j => (exponential_coordinates_all (ι j) (hv j)).mpr
      (exponential_low (hn j) (hv j).measurable (hv j).integrable)) hb

end Shear

end

end JabinWang
