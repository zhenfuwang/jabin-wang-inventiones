import JabinWang.ParticleSlice
import JabinWang.Coordinates

/-!
# Null sets of relative particle positions

Two distinct coordinates of the product measure have the joint cell law.
Translation preserves Lebesgue null sets, so almost-everywhere statements
pull back to their difference, including under the weighted particle laws.
-/

namespace JabinWang
open MeasureTheory MeasureTheory.Measure

variable {N d : ℕ}

/-- Relative positions avoid every fixed Lebesgue null set. -/
theorem relative_ae_pi (i l : Fin N) (hil : i ≠ l) {p : Cell d → Prop}
    (ha : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin N => torusVolume d), p (x i - x l) := by
  have hid : QuasiMeasurePreserving (id : Cell d → Cell d) (torusVolume d) volume :=
    ⟨measurable_id, by rw [map_id]; exact absolutelyContinuous_restrict⟩
  have hsub : QuasiMeasurePreserving (fun z : Cell d × Cell d => z.1 - z.2)
      ((torusVolume d).prod (torusVolume d)) volume := by
    refine QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun y => ?_)
    exact (measurePreserving_sub_right volume y).quasiMeasurePreserving.comp hid
  exact (measurePreserving_pair (torusVolume d) hil.symm).quasiMeasurePreserving.ae (hsub.ae ha)

theorem relative_ae_particleSlice (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ)
    (i l : Fin N) (hil : i ≠ l) {p : Cell d → Prop} (ha : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ z ∂particleSlice ρ s, p (z.2 i - z.2 l) := by
  apply (measurableEmbedding_prodMk_left s).ae_map_iff.mpr
  exact (withDensity_absolutelyContinuous _ _).ae_le (relative_ae_pi i l hil ha)

theorem relative_ae_particleLaw (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ)
    (i l : Fin N) (hil : i ≠ l) {p : Cell d → Prop} (ha : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s, p (z.2 i - z.2 l) :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (Measure.quasiMeasurePreserving_snd.ae (relative_ae_pi i l hil ha))

end JabinWang
