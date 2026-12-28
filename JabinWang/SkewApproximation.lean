import JabinWang.SkewExistence
import JabinWang.ExistenceSystemLimit
import JabinWang.GradientPairingLimit

/-!
# Uniformly bounded approximations of a skew potential
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

variable {U : Ultrafilter ℕ} {q : ℕ → Population N d T} {B : ℕ → Potential d}

namespace Potential

theorem current_limit (A : Potential d) (L : System d E) (hl : PopulationLimit U q v)
    (φ : SpaceTime N d → ℝ) (hφ : MovingConfiguration φ) :
    Tendsto (fun n => current A (L.vector (q n)) L.e φ T) U
      (𝓝 (current A (L.vector v) L.e φ T)) := by
  simp only [← A.variation_integral L _ hφ]
  exact hl _ (A.variation_integrand hφ T).observable

/-- Strong convergence is required only in L¹. The row divergences
need not be bounded in any space of functions. -/
structure Approximation (A : Potential d) (B : ℕ → Potential d) : Prop where
  bounded : ∃ D, ∀ n, (B n).size ≤ D
  limit : ∀ j k, Tendsto
    (fun n => ∫ x, |(B n).coeff j k x - A.coeff j k x| ∂torusVolume d) atTop (𝓝 0)

theorem constant (A : Potential d) : A.Approximation (fun _ => A) := by
  refine ⟨⟨A.size, fun _ => le_rfl⟩, fun j k => ?_⟩
  simp

/-- The L¹ error of a lifted coefficient is multiplied only by the
mass of the time interval. All other factors have mass one. -/
theorem lift_error (T : ℝ) (i : Fin N) {b : Cell d → ℝ} (hb : Measurable b) :
    (∫ z, |b (z.2 i)| ∂region N d T) =
      (volume.restrict (Ioc 0 T)).real Set.univ * ∫ x, |b x| ∂torusVolume d := by
  have hp := measurePreserving_eval (fun _ : Fin N => torusVolume d) i
  have hm := integral_map hp.measurable.aemeasurable
    (hb.abs.aestronglyMeasurable (μ := (base N d).map (fun y => y i)))
  rw [hp.map_eq] at hm
  rw [integral_fun_snd (fun y : Config N d => |b (y i)|),smul_eq_mul]
  exact congrArg (_ * ·) hm.symm

theorem Approximation.error (h : A.Approximation B) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : GradientPairing U q) (hφ : MovingConfiguration φ)
    (i : Fin N) (j k : Fin d) :
    Tendsto (fun n => ∫ z, (q n).w (i,j) z *
      (((B n).coeff j k (z.2 i) - A.coeff j k (z.2 i)) * dx i k φ z) ∂region N d T)
      U (𝓝 0) := by
  obtain ⟨D,hD⟩ := h.bounded
  have hn := (B 0).nonneg.trans (hD 0)
  refine ha.small_mul (i,j) (moving_top T (dx_moving hφ i k))
    (add_nonneg hn A.nonneg) (fun n => (coeff_top (B n) T i j k).sub (coeff_top A T i j k))
    (fun n => ae_of_all _ fun z => ?_) ?_
  · exact (abs_sub _ _).trans (add_le_add (((B n).bound j k _).trans (hD n)) (A.bound j k _))
  have ht := ((h.limit j k).mono_left hU).const_mul ((volume.restrict (Ioc 0 T)).real Set.univ)
  rw [mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n =>
    (lift_error T i (((B n).measurable j k).sub (A.measurable j k))).symm)

end Potential

end Skew

end

end JabinWang
