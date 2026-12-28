import JabinWang.PeriodicCoordinateEntropy

/-!
# Entropy of a law extended by independent uniform coordinates
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d} {u v : Config N m → ℝ}
  {ε : ℝ} {i : Fin N} {j : Fin d}

/-- Lifting along a coordinate selection costs exactly zero additional
entropy. This identity includes the infinite case. -/
theorem projection_kl (c : Fin m ↪ Fin d) (hu : Measurable u)
    (hp : ∀ᵐ y ∂base N m, 0 ≤ u y) (hi : (∫ y, u y ∂base N m) = 1) :
    absoluteKL (base N d) (fun x => u (project c x)) = absoluteKL (base N m) u := by
  have hx := project_measure (N := N) c
  have hr := (integral_preserving hx hu).trans hi
  obtain ⟨hf,he⟩ := absoluteKL_formula (hx.quasiMeasurePreserving.ae hp) hr
  obtain ⟨hf',he'⟩ := absoluteKL_formula hp hi
  have hm := hu.mul hu.log
  have hn := hf.trans ((hx.integrable_comp hm.aestronglyMeasurable).trans hf'.symm)
  by_cases h : absoluteKL (base N m) u = ⊤
  · exact (not_ne_iff.mp (mt hn.mp (not_ne_iff.mpr h))).trans h.symm
  apply (ENNReal.toReal_eq_toReal_iff' (hn.mpr h) h).mp
  rw [he,he']
  exact integral_preserving hx hm

theorem uniformComplement_of_lift (c : Fin m ↪ Fin d)
    (hp : ∀ᵐ y ∂base N m, 0 ≤ u y) (hi : (∫ y, u y ∂base N m) = 1)
    (he : p =ᵐ[base N d] fun x => u (project c x)) : UniformComplement c p := by
  have hm := (integrable_of_integral_eq_one hi).aestronglyMeasurable
  let v := fun y => max (hm.mk u y) 0
  have hv : u =ᵐ[base N m] v := by
    filter_upwards [hp,hm.ae_eq_mk] with y hy hx
    exact hx.trans (max_eq_left (hy.trans_eq hx)).symm
  exact ⟨v,hm.stronglyMeasurable_mk.measurable.max measurable_const,fun _ => le_max_right _ _,
    (integral_congr_ae hv.symm).trans hi,
    he.trans ((project_measure c).quasiMeasurePreserving.ae hv)⟩

end PeriodicFlow

end JabinWang
