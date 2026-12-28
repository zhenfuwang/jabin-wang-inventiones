import JabinWang.PeriodicExactSolution
import JabinWang.PeriodicParts

/-!
# Smooth periodic coefficients as observed models
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

/-- A physical velocity with the indicated scalar components. -/
noncomputable def smoothField (e : Fin d → E) (H : Fin d → Cell d → ℝ) (x : Cell d) :=
  ∑ j, H j x • e j

theorem smooth_component (he : Orthonormal ℝ e) (H : Fin d → Cell d → ℝ) (j : Fin d) :
    fieldComponent (smoothField e H) e j = H j := by
  funext x
  simp [smoothField,fieldComponent,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp he]

theorem smooth_field_continuous (e : Fin d → E) (hH : ∀ j, PeriodicTest (H j)) :
    Continuous (smoothField e H) :=
  continuous_finset_sum _ fun j _ => (hH j).1.continuous.smul continuous_const

theorem smooth_field_divergence (he : Orthonormal ℝ e) (hH : ∀ j, PeriodicTest (H j)) :
    BoundedDivergence (smoothField e H) (classicalDivergence H) e := by
  have hd := classicalDivergence_test hH
  refine ⟨(smooth_field_continuous e hH).stronglyMeasurable,fun a x =>
    Finset.sum_congr rfl fun j _ => congrArg (· • e j) ((hH j).2 a x),
    hd.1.continuous.measurable,hd.2,hd.memLp_top_cell,?_⟩
  intro φ hf
  have hc (x j) : ⟪smoothField e H x,e j⟫ = H j x :=
    congrFun (smooth_component he H j) x
  simp only [hc]
  have hi (j) (_ : j ∈ Finset.univ) := (hf.partial j).integrable_mul_right (hH j).integrable
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  exact ((integrableKernel_of_smooth hH).divergence.action φ hf).symm

theorem smooth_field_bounded (he : Orthonormal ℝ e) (hH : ∀ j, PeriodicTest (H j)) :
    MemLp (smoothField e H) ∞ (torusVolume d) := by
  choose L hL using fun j => (hH j).bounded
  refine memLp_top_of_bound (smooth_field_continuous e hH).aestronglyMeasurable
    (∑ j, L j) (ae_of_all _ fun x => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul,he.norm_eq_one,mul_one]
  exact hL j x

theorem smooth_kernel_membership (hK : ∀ j, PeriodicTest (K j))
    (hz : ∀ j, (∫ x, K j x ∂torusVolume d) = 0) :
    NegSobolev (functionKernel K) ∧ NegSobolev (kernelDiv (functionKernel K)) := by
  choose L hL using fun j => (hK j).bounded
  let B := ∑ i, |L i|
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hc (j x) : |K j x| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (hL j x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |L i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)))
  have hm (i) := (hK i).1.continuous.measurable
  have hp (i) := (hK i).2
  exact ⟨functionKernel_mem hm hp hb hc hz,functionKernel_div_mem hm hp hb hc⟩

theorem smooth_model (he : Orthonormal ℝ e)
    (hH : ∀ j, PeriodicTest (H j)) (hK : ∀ j, PeriodicTest (K j)) :
    ObservedModel (N := N) (fun _ => True) e (smoothField e H)
      (classicalDivergence H) (functionKernel K) H K :=
  (DriftModel.smooth hH hK).full fun j =>
    ⟨EventuallyEq.of_eq (smooth_component he H j),fun _ _ => rfl⟩

end PeriodicFlow

end JabinWang
