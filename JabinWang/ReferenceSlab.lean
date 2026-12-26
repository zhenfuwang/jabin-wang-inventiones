import JabinWang.ReflectedTime
import JabinWang.SliceDerivatives
import JabinWang.ReferenceGrowth

/-!
# Spatial derivatives and bounds on a finite time interval

Outside the interval the measurable fields can be assigned arbitrary
values. Reflection freezes at an interior slice where the Sobolev
identities and almost-everywhere bounds hold.
-/

namespace JabinWang
open MeasureTheory Set Filter

variable {d : ℕ} {E : Type*} {t a c G A L B : ℝ}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E}

/-- First and second weak spatial partials at a single time. -/
def SpatialDerivatives (f : Cell d → ℝ) (D : InteractionFields (Cell d) d) : Prop :=
  (∀ j, WeakPartial volume f (D.grad j) (Pi.single j 1)) ∧
  ∀ k, let j := finProdFinEquiv.symm k
       WeakPartial volume (D.grad j.1) (D.hess k) (Pi.single j.2 1)

/-- Regularity of a representative of the reference solution on the closed
slab. The spatial weak derivative identities hold at almost every time. -/
structure ReferenceSlab (r : ℝ → Cell d → ℝ) (P : ℝ → InteractionFields (Cell d) d)
    (R : ReferenceEquation (Cell d) E) (t : ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ)
  measurable : Measurable (Function.uncurry r)
  periodic : ∀ s ∈ Icc 0 t, ∀ b : Fin d → ℤ, Function.Periodic (r s) (fun j => (b j : ℝ))
  grad : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2)
  hess : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2)
  hess_periodic : ∀ s ∈ Icc 0 t, ∀ k, ∀ b : Fin d → ℤ,
    Function.Periodic ((P s).hess k) (fun j => (b j : ℝ))
  time : Measurable (Function.uncurry R.dt)
  spatial : ∀ᵐ s ∂volume.restrict (Icc 0 t), SpatialDerivatives (r s) (P s)

/-- The sign reverses under reflection. Only the time derivative is
used outside the interval when testing the equation. -/
noncomputable def reflectEquation (R : ReferenceEquation (Cell d) E) (t a : ℝ) :
    ReferenceEquation (Cell d) E :=
  { R with dt := fun s x => reflectedSign t a s * R.dt (reflectedTime t a s) x }

theorem reflectEquation_eq (ha : a ∈ Ioo 0 t) :
    EqOn (reflectEquation R t a).dt R.dt (Icc 0 t) := by
  intro s hs
  funext x
  simp [reflectEquation, reflectedSign_eq ha hs, reflectedTime_eq hs a]

/-- An affine bound on the time derivative on the original slab. -/
def TimeGrowth (R : ReferenceEquation (Cell d) E)
    (P : ℝ → InteractionFields (Cell d) d) (t L B : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂(volume : Measure (Cell d)),
    |R.dt s x| ≤ L * (∑ k, |(P s).hess k x|) + B

/-- A single good slice suffices for every spatial component and for
the bound on the time derivative. -/
theorem ReferenceSlab.goodSlice (h : ReferenceSlab r P R t) (ht : 0 < t)
    (hb : TimeGrowth R P t L B) :
    ∃ a ∈ Ioo 0 t, SpatialDerivatives (r a) (P a) ∧
      ∀ᵐ x ∂(volume : Measure (Cell d)), |R.dt a x| ≤ L * (∑ k, |(P a).hess k x|) + B := by
  obtain ⟨a, ha, hat⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict (h.spatial.and hb))).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr ht)
  exact ⟨a, hat, ha (Ioo_subset_Icc_self hat)⟩

end JabinWang
