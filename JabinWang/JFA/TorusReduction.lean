import JabinWang.JFA.TorusTiling

/-!
# Modulo-lattice reduction and the essential norm

The norm of a periodic force on the covering space is exactly its
essential supremum on one cell. No measurability of the original
representative on individual faces is required.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

def translate (C : TorusCell V) (k : Fin C.dim → ℤ) :=
  C.coord.symm fun i => -(k i : ℝ)

def index (C : TorusCell V) (x : V) : Fin C.dim → ℤ := fun i => ⌊C.coord x i⌋

def reduce (C : TorusCell V) (x : V) := x + C.translate (C.index x)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem translate_mem (C : TorusCell V) (k : Fin C.dim → ℤ) : C.translate k ∈ C.lattice :=
  fun i => ⟨-(k i),by simp [translate]⟩

theorem reduce_measurable (C : TorusCell V) : Measurable C.reduce := by
  have h : Measurable C.index :=
    measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp C.coord.continuous.measurable).floor
  exact measurable_id.add ((measurable_of_countable C.translate).comp h)

theorem reduce_mem (C : TorusCell V) (dx : Measure V) [dx.IsAddHaarMeasure] :
    ∀ᵐ x ∂dx, C.reduce x ∈ C.region := by
  filter_upwards [C.off_faces dx] with x hx
  intro j
  simp only [reduce,translate,index,map_add,Pi.add_apply,ContinuousLinearEquiv.apply_symm_apply]
  have h := (Int.floor_le (C.coord x j)).lt_of_ne (hx j _).symm
  exact ⟨by linarith,by linarith [Int.lt_floor_add_one (C.coord x j)]⟩

theorem reduce_ae (C : TorusCell V) {P : V → Prop} (h : ∀ᵐ x ∂dx.restrict C.region, P x) :
    ∀ᵐ x ∂dx, P (C.reduce x) := by
  rw [ae_restrict_iff' C.region_open.measurableSet] at h
  have hh (k : Fin C.dim → ℤ) : ∀ᵐ x ∂dx, x + C.translate k ∈ C.region → P (x + C.translate k) :=
    (measurePreserving_add_right dx (C.translate k)).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hh,C.reduce_mem dx] with x hx hy
  exact hx (C.index x) hy

/-- The interaction is specified on the lift with the norm and
measurability assumptions confined to the fundamental cell. -/
structure Kernel (C : TorusCell V) (dx : Measure V) (k : V → V) : Prop where
  periodic : ∀ a ∈ C.lattice, Function.Periodic k a
  bounded : MemLp k ∞ (dx.restrict C.region)

namespace Kernel
variable {k : V → V} (h : C.Kernel dx k)
include h

omit [BorelSpace V] [FiniteDimensional ℝ V] [dx.IsAddHaarMeasure] in
theorem invariant (x : V) : k (C.reduce x) = k x := h.periodic _ (C.translate_mem _) _

theorem norm_eq : eLpNorm k ∞ dx = eLpNorm k ∞ (dx.restrict C.region) := by
  refine le_antisymm ?_ (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hb : ∀ᵐ x ∂dx.restrict C.region, ‖k x‖ₑ ≤ eLpNorm k ∞ (dx.restrict C.region) := by
    rw [eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  have hu : ∀ᵐ x ∂dx, ‖k x‖ ≤ (eLpNorm k ∞ (dx.restrict C.region)).toReal := by
    filter_upwards [C.reduce_ae hb] with x hx
    rw [h.invariant] at hx
    simpa only [toReal_enorm'] using ENNReal.toReal_mono h.bounded.2.ne hx
  rw [eLpNorm_exponent_top (μ := dx)]
  exact (eLpNormEssSup_le_of_ae_bound hu).trans_eq (ENNReal.ofReal_toReal h.bounded.2.ne)

theorem lift : MemLp k ∞ dx := by
  refine ⟨?_,h.norm_eq.trans_lt h.bounded.2⟩
  have hm := h.bounded.1
  refine (hm.stronglyMeasurable_mk.comp_measurable C.reduce_measurable).aestronglyMeasurable.congr ?_
  filter_upwards [C.reduce_ae hm.ae_eq_mk] with x hx
  exact hx.symm.trans (h.invariant x)

end Kernel

end
end JabinWang.JFA.TorusCell
