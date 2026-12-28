import JabinWang.ShearFormSolution

/-!
# Reading the weak speed scale in physical or transverse dimension
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {θ : ℝ} {c : Cell m}

variable {q B : ℝ}

theorem weak_speed (he : Orthonormal ℝ e) (hg : Measurable g) :
    WeakTail (torusVolume (m+1)) q (fun x => ‖field e g x‖) B ↔
      WeakTail (torusVolume m) q g B := by
  have hp := transverse_preserving m
  have hF (x) : ‖field e g x‖ = |g (transverse x)| :=
    (norm_field he _ _).trans (Real.norm_eq_abs _)
  constructor
  · intro h
    refine ⟨h.pos,hg,fun t ht => ?_⟩
    have hm : MeasurableSet {y | t ≤ |g y|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp hg)
    have hv := h.tail t ht
    simp only [hF,abs_abs] at hv
    change (torusVolume (m+1)).real (transverse ⁻¹' {y | t ≤ |g y|}) ≤ _ at hv
    rw [Measure.real,hp.measure_preimage hm.nullMeasurableSet] at hv
    exact hv
  intro h
  simpa only [hF,Function.comp_def] using h.abs.comp hp

theorem weak_of_small_norm (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hF : BoundedDivergence (field e g) 0 e) (hq : 1 ≤ q) {ε : ℝ}
    (hb : eLpNorm (field e g) (ENNReal.ofReal q) (torusVolume (m+1)) < ENNReal.ofReal ε) :
    ∃ B, WeakTail (torusVolume m) q g B := by
  have hi : MemLp (field e g) (ENNReal.ofReal q) (torusVolume (m+1)) :=
    ⟨hF.measurable.aestronglyMeasurable,hb.trans_le le_top⟩
  obtain ⟨B,h⟩ := WeakTail.of_memLp hq hF.measurable.norm.measurable hi.norm
  exact ⟨B,(weak_speed e.orthonormal (speed_of_divergence e hF).measurable).mp h⟩

end

end Shear

end JabinWang
