import JabinWang.JFA.WalkPath
import JabinWang.JFA.CellTranslation

/-!
# Volume conservation of the kinetic splitting

Velocity translations can depend measurably on all positions. Position
translations depend on velocities and can be reduced modulo a lattice.
Neither change of variables uses a derivative of the interaction.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} {N : ℕ}

/-- A choice of position representatives and its translation law. -/
structure Translations (dx : Measure V) where
  wrap : V → V
  measurable : Measurable wrap
  preserve : ∀ a : V, MeasurePreserving (fun x => wrap (x + a)) dx dx
  inverse : ∀ᵐ x ∂dx, ∀ a, wrap (wrap (x + a) - a) = x

def flat (dx : Measure V) [dx.IsAddHaarMeasure] : Translations dx where
  wrap := id
  measurable := measurable_id
  preserve := measurePreserving_add_right dx
  inverse := ae_of_all _ fun _ _ => add_sub_cancel_right _ _

def periodic (C : TorusCell V) (dx : Measure V) [dx.IsAddHaarMeasure] :
    Translations (dx.restrict C.region) where
  wrap := C.reduce
  measurable := C.reduce_measurable
  preserve := C.preserve_reduce_add dx
  inverse := (ae_restrict_mem C.region_open.measurableSet).mono fun _ hx => C.reduce_cancel hx

variable [SigmaFinite dx] [SigmaFinite dv]

def stream (D : Translations dx) (dv : Measure V) [SigmaFinite dv] (h : ℝ) :
    Shuffle (dx.prod dv) where
  fwd z := (D.wrap (z.1 + h • z.2),z.2)
  back z := (D.wrap (z.1 - h • z.2),z.2)
  mp := by
    have ht := (MeasurePreserving.id dv).skew_product (μc := dx)
      (g := fun v x => D.wrap (x + h • v))
      (D.measurable.comp (measurable_snd.add (measurable_const.smul measurable_fst)))
      (ae_of_all _ fun v => (D.preserve (h • v)).map_eq)
    exact Measure.measurePreserving_swap.comp (ht.comp Measure.measurePreserving_swap)
  rev := (D.measurable.comp (measurable_fst.sub
    (measurable_const.smul measurable_snd))).prodMk measurable_snd
  cancel := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae D.inverse] with z hz
    exact Prod.ext (hz (h • z.2)) rfl

def streamN (D : Translations dx) (dv : Measure V) [SigmaFinite dv] (h : ℝ) (N : ℕ) :
    Shuffle (iid (dx.prod dv) N) where
  fwd z i := (stream D dv h).fwd (z i)
  back z i := (stream D dv h).back (z i)
  mp := measurePreserving_pi _ _ (f := fun _ => (stream D dv h).fwd) fun _ => (stream D dv h).mp
  rev := measurable_pi_lambda _ fun i => (stream D dv h).rev.comp (measurable_pi_apply i)
  cancel := by
    have hc (i : Fin N) := (Measure.quasiMeasurePreserving_eval
      (fun _ => dx.prod dv) i).ae (stream D dv h).cancel
    filter_upwards [ae_all_iff.mpr hc] with z hz
    exact funext hz

variable [dv.IsAddHaarMeasure]

def accelerate (dx dv : Measure V) [SigmaFinite dx] [dv.IsAddHaarMeasure]
    (u : V → V) (hu : Measurable u) : Shuffle (dx.prod dv) where
  fwd z := (z.1,z.2 + u z.1)
  back z := (z.1,z.2 - u z.1)
  mp := (MeasurePreserving.id dx).skew_product (g := fun x v => v + u x)
    (measurable_snd.add (hu.comp measurable_fst))
    (ae_of_all _ fun x => (measurePreserving_add_right dv (u x)).map_eq)
  rev := measurable_fst.prodMk (measurable_snd.sub (hu.comp measurable_fst))
  cancel := ae_of_all _ fun _ => Prod.ext rfl (add_sub_cancel_right _ _)

def accelerateN (dx dv : Measure V) [SigmaFinite dx] [dv.IsAddHaarMeasure]
    (u : (Fin N → V) → Fin N → V) (hu : Measurable u) : Shuffle (iid (dx.prod dv) N) where
  fwd z i := ((z i).1,(z i).2 + u (fun j => (z j).1) i)
  back z i := ((z i).1,(z i).2 - u (fun j => (z j).1) i)
  mp := by
    have h := measurePreserving_arrowProdEquivProdArrow V V (Fin N) (fun _ => dx) (fun _ => dv)
    have ht := (MeasurePreserving.id (iid dx N)).skew_product (μc := iid dv N)
      (g := fun x v i => v i + u x i)
      (measurable_snd.add (hu.comp measurable_fst))
      (ae_of_all _ fun x => (measurePreserving_pi (fun _ => dv) (fun _ => dv)
        (f := fun i v => v + u x i) fun i => measurePreserving_add_right dv (u x i)).map_eq)
    exact h.symm.comp (ht.comp h)
  rev := by
    have hm : Measurable (fun z : Fin N → Phase V => u (fun j => (z j).1)) :=
      hu.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst)
    exact measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst.prodMk
      ((measurable_pi_apply i).snd.sub ((measurable_pi_apply i).comp hm))
  cancel := ae_of_all _ fun z => funext fun i => Prod.ext rfl (add_sub_cancel_right _ _)

end
end JabinWang.JFA.Split
