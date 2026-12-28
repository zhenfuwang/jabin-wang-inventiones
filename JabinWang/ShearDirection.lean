import JabinWang.ShearModeLower
import JabinWang.SingularDivergence

/-!
# An integrable shear and its distributional divergence
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

open FlowEnergy Inviscid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {u : ℝ × Cell d → ℝ}
  {P : Fin d → Cell d → ℝ} {F : Cell d → E}

noncomputable def shear (i : Fin d) (e : Fin d → E) (f : Cell d → ℝ) (x : Cell d) :=
  f x • e i

theorem shear_component (he : Orthonormal ℝ e) (i j : Fin d) (f : Cell d → ℝ) (x : Cell d) :
    ⟪shear i e f x, e j⟫ = if i = j then f x else 0 := by
  simp [shear, real_inner_smul_left, orthonormal_iff_ite.mp he]

theorem Profile.integral_partial (hf : Profile i f) (hz : PeriodicTest z) :
    (∫ x, f x * cellPartial i z x ∂torusVolume d) = 0 := by
  have hl := periodic_locallyIntegrable hf.periodic hf.integrable
  have hm := ((smoothSeq_torus_L1 hl).smul_of_bounded (hz.partial i).memLp_top_cell).integral
  simp only [mul_comm (f _)]
  refine tendsto_nhds_unique_of_eventuallyEq hm tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  have hs : PeriodicTest (smoothSeq volume f n) :=
    ⟨smoothSeq_smooth hl n, fun b => smoothSeq_periodic (hf.periodic b) n⟩
  have ht : Transverse i (smoothSeq volume f n) :=
    fun s => smoothSeq_periodic (hf.transverse s) n
  have h := hs.parts hz i
  simpa [ht.partial hs, mul_comm, eq_comm] using h

theorem Profile.divergence (hf : Profile i f) (he : Orthonormal ℝ e) :
    BoundedDivergence (shear i e f) 0 e := by
  refine ⟨hf.measurable.stronglyMeasurable.smul stronglyMeasurable_const,
    fun b x => by simp only [shear,hf.periodic b x], measurable_const, fun _ _ => rfl,
    MemLp.zero, fun ψ hψ => ?_⟩
  simp only [shear_component he, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Pi.zero_apply, integral_zero, hf.integral_partial hψ, neg_zero, and_true]
  exact (hψ.partial i).integrable_mul_right hf.integrable

theorem zero_field (e : Fin d → E) : BoundedDivergence (0 : Cell d → E) 0 e := by
  refine ⟨stronglyMeasurable_const, fun _ _ => rfl, measurable_const, fun _ _ => rfl,
    MemLp.zero, fun ψ _ => ?_⟩
  simp

theorem kernel_divergence (hv : Slice v P B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    RelativeFlow.Divergence (fun j => kernelConvolution κ j v)
      (kernelConvolution (kernelDiv κ) () v) := by
  have h := SingularFlow.velocity_divergence hv hC he (zero_field e) hk hd
  unfold SingularFlow.velocity SingularFlow.divergence at h
  simpa using h

end ShearRegularity

end JabinWang
