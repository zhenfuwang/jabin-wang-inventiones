import JabinWang.ShearCoordinateForm

/-!
# Preservation of each form constant under arbitrary coordinate embeddings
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

theorem relabel_active (ι j : Fin m ↪ Fin d) :
    ∃ σ₀ : Equiv.Perm (Fin d), ∀ i, σ₀ (ι i) = j i := by
  classical
  let e := Equiv.ofInjective ι ι.injective
  let f := Equiv.ofInjective j j.injective
  let u := e.symm.trans f
  refine ⟨u.extendSubtype,fun i => ?_⟩
  rw [u.extendSubtype_apply_of_mem _ (mem_range_self i)]
  change ((f (e.symm (e i))) : Fin d) = j i
  rw [e.symm_apply_apply]
  rfl

theorem some_lift_bound (hle : m ≤ d) (h : FormBound g C) :
    ∃ j : Fin m ↪ Fin d, FormBound (g ∘ coordinates j) C := by
  induction hle with
  | refl => exact ⟨Function.Embedding.refl _,h⟩
  | @step d hd ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨j.trans (Fin.succEmb d),form_lift hj⟩

/-- The full set of form constants, including the optimal one if
attained, is independent of the unused coordinates. -/
theorem coordinates_bound (ι : Fin m ↪ Fin d) (hg : Measurable g) :
    FormBound (g ∘ coordinates ι) C ↔ FormBound g C := by
  refine ⟨bound_restrict ι hg,fun h => ?_⟩
  have hm : m ≤ d := by simpa using Fintype.card_le_of_embedding ι
  obtain ⟨j,hj⟩ := some_lift_bound hm h
  obtain ⟨σ₀,hσ₀⟩ := relabel_active ι j
  apply bound_restrict σ₀.toEmbedding (hg.comp (coordinates_preserving ι).measurable)
  have he : (g ∘ coordinates ι) ∘ coordinates σ₀.toEmbedding = g ∘ coordinates j := by
    funext x
    exact congrArg g (funext fun i => congrArg x (hσ₀ i))
  rwa [he]

theorem coordinates_form (ι : Fin m ↪ Fin d) (hg : Measurable g) :
    FormMultiplier (g ∘ coordinates ι) ↔ FormMultiplier g :=
  exists_congr fun _ => coordinates_bound ι hg

end Shear

end

end JabinWang
