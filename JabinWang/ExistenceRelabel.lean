import JabinWang.ExistenceTest
import JabinWang.JointProjection

/-!
# Permuting labels in space-time tests
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)

noncomputable def shuffle (d : ℕ) (e : Perm N) : SpaceTime N d ≃ᵐ SpaceTime N d :=
  (MeasurableEquiv.refl ℝ).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Cell d) e).symm

theorem shuffle_apply (e : Perm N) (z : SpaceTime N d) :
    shuffle d e z = (z.1, z.2 ∘ e) := rfl

theorem shuffle_comp (e f : Perm N) (z : SpaceTime N d) :
    shuffle d f (shuffle d e z) = shuffle d (e * f) z := rfl

theorem shuffle_preserves (d : ℕ) (T : ℝ) (e : Perm N) :
    MeasurePreserving (shuffle d e) (region N d T) (region N d T) :=
  (MeasurePreserving.id (volume.restrict (Ioc 0 T))).prod
    (measurePreserving_piCongrLeft (fun _ : Fin N => torusVolume d) e).symm

theorem shuffle_moving {φ : SpaceTime N d → ℝ} (h : MovingConfiguration φ) (e : Perm N) :
    MovingConfiguration (fun z => φ (shuffle d e z)) :=
  ⟨h.smooth.comp (contDiff_fst.prodMk
    ((labelProjection d e.toEmbedding).contDiff.comp contDiff_snd)),
    fun t a x => h.periodic t (a ∘ e) (x ∘ e)⟩

theorem dx_shuffle {φ : SpaceTime N d → ℝ} (h : MovingConfiguration φ) (e : Perm N)
    (i : Fin N) (j : Fin d) :
    dx (e i) j (fun z => φ (shuffle d e z)) = fun z => dx i j φ (shuffle d e z) :=
  funext fun z => (h.slice z.1).project_partial e.toEmbedding i j z.2

theorem dt_shuffle (φ : SpaceTime N d → ℝ) (e : Perm N) :
    dt (fun z => φ (shuffle d e z)) = fun z => dt φ (shuffle d e z) := rfl

noncomputable def Test.relabel (u : Test N d T) (e : Perm N) : Test N d T :=
  ⟨fun z => u.val (shuffle d e z), shuffle_moving u.moving e,
    fun x => u.terminal (x ∘ e)⟩

end JabinWang.Existence
