import JabinWang.ShearModulatedMarginal

/-!
# An exchangeable power bias with nonuniform longitudinal coordinates
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {T σ θ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}
  {κ : KernelDistribution (m+1)}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}

open Real Waves

variable {a b : ℝ} {u : Cell m → ℝ}

def tilted (N m : ℕ) (b : ℝ) : State N m → ℝ :=
  randomLabel N (modulated (density b))

theorem tilted_finite (hN : 0 < N) (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    FiniteEntropyDensity (base N m) (tilted N m b) ∧
    absoluteKL (base N m) (tilted N m b) ≤
      absoluteKL (torusVolume (m+1)) (modulated (density b)) :=
  randomLabel_entropy hN (modulated_measurable (density_measurable m b))
    (modulated_nonneg (density_nonneg hm hb hd))
    (modulated_finite (density_measurable m b) (finite hm hb hd))

theorem tilted_symmetric (N m : ℕ) (b : ℝ) :
    ExchangeableDensity (torusVolume (m+1)) (tilted N m b) :=
  randomLabel_exchangeable _ _ _

theorem tilted_not_lifted (hN : 0 < N) (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    ¬ Lifted (tilted N m b) :=
  modulated_not_lifted hN (density_measurable m b) (finite hm hb hd)

theorem tilted_site (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) (i : Fin N) :
    site i (tilted N m b) = site i (initial N m b) :=
  modulated_site (density_measurable m b) (density_nonneg hm hb hd) (finite hm hb hd) i

theorem tilted_admissible (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    Admissible (tilted N m b) g σ T ↔ Admissible (initial N m b) g σ T :=
  ⟨fun h => h.transfer fun i => ⟨i,(tilted_site hm hb hd i).symm⟩,
    fun h => h.transfer fun i => ⟨i,tilted_site hm hb hd i⟩⟩

theorem speed_iff_site (he : Orthonormal ℝ e) (hg : Measurable g) (i : Fin N) :
    Integrable (fun x => ‖field e g (x i)‖) (lawOfDensity (base N m) p) ↔
      Integrable g (site i p) := by
  rw [site,integrable_map_measure hg.aestronglyMeasurable
    (observe i).continuous.measurable.aemeasurable,
    ← integrable_norm_iff (hg.comp (observe i).continuous.measurable).aestronglyMeasurable]
  simp only [norm_field he,Function.comp_def,observe_apply]

theorem tilted_speed {t : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : b < m)
    (ht : 0 < t) (he : Orthonormal ℝ e) (i : Fin N) :
    Integrable (fun x => ‖field e (profile t a) (x i)‖)
      (lawOfDensity (base N m) (tilted N m b)) ↔ a + b < m := by
  rw [← initial_speed hm ha hb hd ht he i,speed_iff_site he (profile_measurable m _ _),
    tilted_site hm hb hd,speed_iff_site he (profile_measurable m _ _)]

end

end Shear

end JabinWang
