import JabinWang.PairSobolev
import JabinWang.ParticleSlice

/-!
# Smooth joint tests along ordered selections of labels

Projection commutes with a derivative in a selected position.
Absolute continuity of the projected law permits passage to tests
specified only almost everywhere.
-/

namespace JabinWang
open MeasureTheory
open scoped ContDiff

variable {N k d : ℕ} {g : (Fin k → Cell d) → ℝ}

noncomputable def labelProjection (d : ℕ) (a : Fin k ↪ Fin N) :
    (Fin N → Cell d) →L[ℝ] (Fin k → Cell d) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (a i)

theorem labelProjection_apply (a : Fin k ↪ Fin N) (x : Fin N → Cell d) :
    labelProjection d a x = x ∘ a := rfl

theorem labelProjection_single (a : Fin k ↪ Fin N) (i : Fin k) (v : Cell d) :
    labelProjection d a (Pi.single (a i) v) = Pi.single i v := by
  ext l
  simp [labelProjection_apply, Pi.single_apply]

theorem JointPeriodicTest.project (h : JointPeriodicTest g) (a : Fin k ↪ Fin N) :
    JointPeriodicTest (fun x : Fin N → Cell d => g (x ∘ a)) :=
  ⟨h.1.comp (labelProjection d a).contDiff, fun b x => h.2.1 (b ∘ a) (x ∘ a),
    h.2.2.imp fun _ hC x => hC (x ∘ a)⟩

theorem JointPeriodicTest.project_partial (h : JointPeriodicTest g) (a : Fin k ↪ Fin N)
    (i : Fin k) (j : Fin d) (x : Fin N → Cell d) :
    jointPartial (a i) j (fun y => g (y ∘ a)) x = jointPartial i j g (x ∘ a) := by
  have he := ((h.1.differentiable (by simp) (x ∘ a)).hasFDerivAt.comp x
    (labelProjection d a).hasFDerivAt).fderiv
  change fderiv ℝ (g ∘ labelProjection d a) x _ = _
  rw [he, ContinuousLinearMap.comp_apply, labelProjection_single]
  rfl

theorem particleSlice_projection (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ)
    (a : Fin k ↪ Fin N) {P : (Fin k → Cell d) → Prop} (ha : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ z ∂particleSlice ρ s, P (z.2 ∘ a) := by
  apply (measurableEmbedding_prodMk_left s).ae_map_iff.mpr
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((measurePreserving_projection (torusVolume d) a).quasiMeasurePreserving.ae
      ((joint_volume_ac k d).ae_le ha))

end JabinWang
