import JabinWang.JFA.MeanForceLimit
import JabinWang.JFA.KineticStreaming

/-!
# Periodic profiles on the covering space

The arguments about gradients use ordinary derivatives on the cover.
Each wrapped translate differs by a period of the profile.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}

def Translations.reducePhase (D : Translations dx) (z : Phase V) : Phase V := (D.wrap z.1,z.2)

def Stable {E : Type*} (D : Translations dx) (p : Phase V → E) :=
  ∀ x, Function.Periodic p (D.wrap x - x,0)

def CompatibleKernel (D : Translations dx) (l : V → V) :=
  ∀ x, Function.Periodic l (D.wrap x - x)

variable {E : Type*} {D : Translations dx} {F : Phase V → E}

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem Stable.reduce (hp : Stable D F) (z : Phase V) : F (D.reducePhase z) = F z := by
  have he : D.reducePhase z = z + (D.wrap z.1-z.1,0) :=
    Prod.ext (add_sub_cancel _ _).symm (add_zero _).symm
  rw [he,hp z.1 z]

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem Stable.fderiv (hp : Stable D p) : Stable D (fderiv ℝ p) := by
  intro x y
  rw [← fderiv_comp_add_right,show (fun z => p (z + (D.wrap x - x,0))) = p from
    funext (hp x)]

variable (C : TorusCell V) (dx dv : Measure V) [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem stable_flat (F : Phase V → E) : Stable (flat dx) F := by
  intro x y
  rcases y with ⟨y,v⟩
  simp [flat]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem compatible_flat (l : V → V) : CompatibleKernel (flat dx) l := by
  intro x y
  simp [flat]

theorem stable_cell : Stable (periodic C dx) F ↔
    ∀ a ∈ C.lattice, Function.Periodic F (a,0) := by
  constructor
  · intro h a ha z
    have he := h.reduce (z+(a,0))
    refine he.symm.trans (Eq.trans ?_ (h.reduce z))
    simp [Translations.reducePhase,periodic,C.reduce_add ha]
  intro h x
  apply h
  change C.reduce x - x ∈ C.lattice
  rw [TorusCell.reduce,add_sub_cancel_left]
  exact C.translate_mem _

theorem compatible_cell {l : V → V} (h : ∀ a ∈ C.lattice, Function.Periodic l a) :
    CompatibleKernel (periodic C dx) l := by
  intro x
  apply h
  change C.reduce x - x ∈ C.lattice
  rw [TorusCell.reduce,add_sub_cancel_left]
  exact C.translate_mem _

theorem determines_flat : Determines (dx.prod dv) (flat dx).reducePhase :=
  fun _ _ hp hq _ _ h => Measure.eq_of_ae_eq h hp hq

theorem wrap_ae {P : Phase V → Prop} (h : ∀ᵐ z ∂C.phase dx dv, P z) :
    ∀ᵐ z ∂dx.prod dv, P (C.wrap z) := by
  rw [C.phase_eq,ae_restrict_iff' C.strip_open.measurableSet] at h
  have hh (k : Fin C.dim → ℤ) : ∀ᵐ z ∂dx.prod dv,
      z + (C.translate k,0) ∈ C.strip → P (z + (C.translate k,0)) :=
    (measurePreserving_add_right (dx.prod dv) _).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hh,Measure.quasiMeasurePreserving_fst.ae (C.reduce_mem dx)]
    with z hz he
  have hu := hz (C.index z.1) ⟨he,mem_univ _⟩
  rcases z with ⟨z,v⟩
  simpa [TorusCell.wrap,TorusCell.reduce] using hu

theorem determines_cell : Determines (C.phase dx dv) (periodic C dx).reducePhase := by
  intro p q hp hq ip iq he
  refine Measure.eq_of_ae_eq (μ := dx.prod dv) ?_ hp hq
  filter_upwards [wrap_ae C dx dv he] with z hz
  exact (ip z).symm.trans (hz.trans (iq z))


end
end JabinWang.JFA.Split
