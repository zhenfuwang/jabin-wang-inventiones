import JabinWang.SkewFlux
import JabinWang.SingularReference

/-!
# Periodic skew representatives of essentially bounded matrices
-/

namespace JabinWang

open MeasureTheory Filter Set Inviscid
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

namespace Potential

variable (A : Potential d)

theorem onCell : SkewOnCell A.coeff := fun j k => ae_of_all _ (A.skew j k)

theorem top (j k : Fin d) : MemLp (A.coeff j k) ∞ (torusVolume d) :=
  memLp_top_of_bound (A.measurable j k).aestronglyMeasurable A.size (ae_of_all _ (A.bound j k))

theorem negative : NegSobolev (potentialKernel A.coeff) :=
  ⟨A.size,A.nonneg,A.coeff,potentialKernel_isPotential _,fun j k =>
    ⟨A.measurable j k,A.periodic j k,ae_of_all _ (A.bound j k)⟩⟩

/-- There is no cost in the essential bound when fixing an everywhere
skew, periodic representative of a matrix given on the cell. -/
theorem of_bound (hR : 0 ≤ R) (hm : ∀ j k, AEMeasurable (W j k) (torusVolume d))
    (hb : ∀ j k, ∀ᵐ x ∂torusVolume d, |W j k x| ≤ R) (hs : SkewOnCell W) :
    ∃ A : Potential d, A.size = R ∧ (∀ j k, A.coeff j k =ᵐ[torusVolume d] W j k) ∧
      potentialKernel A.coeff = potentialKernel W := by
  choose V hv hp he using fun j k => cell_periodic_version (hm j k)
  let H j k := boundedDiv (V j k) R
  have hH (j k) : Measurable (H j k) := measurable_const.max (measurable_const.min (hv j k))
  have h₁ (j k) : H j k =ᵐ[torusVolume d] W j k := by
    filter_upwards [he j k,hb j k] with x hx hi
    unfold H boundedDiv
    rw [hx,min_eq_right (abs_le.mp hi).2,max_eq_right (abs_le.mp hi).1]
  let M j k x := (H j k x - H k j x) / 2
  have h₂ (j k) : M j k =ᵐ[torusVolume d] W j k := by
    filter_upwards [h₁ j k,h₁ k j,hs j k] with x hx hy hz
    unfold M
    rw [hx,hy,hz]
    ring
  have hM (j k) : Measurable (M j k) := ((hH j k).sub (hH k j)).div_const _
  have hP (j k) (z : Fin d → ℤ) : Function.Periodic (M j k) (fun i => (z i : ℝ)) := by
    intro x
    simp only [M,H,boundedDiv,hp j k z x,hp k j z x]
  have hS (j k x) : M j k x = -M k j x := by unfold M; ring
  have hB (j k x) : |M j k x| ≤ R := by
    have h := (abs_sub _ _).trans (add_le_add (boundedDiv_bound (V j k) hR x)
      (boundedDiv_bound (V k j) hR x))
    unfold M
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold H
    linarith
  refine ⟨⟨M,hM,hP,hS,R,hR,hB⟩,rfl,h₂,?_⟩
  funext j φ
  exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ =>
    integral_congr_ae ((h₂ j k).mul (ae_eq_refl _)))

theorem of_top (hm : ∀ j k, MemLp (W j k) ∞ (torusVolume d)) (hs : SkewOnCell W) :
    ∃ A : Potential d, (∀ j k, A.coeff j k =ᵐ[torusVolume d] W j k) ∧
      potentialKernel A.coeff = potentialKernel W := by
  let D j k := (eLpNorm (W j k) ∞ (torusVolume d)).toReal
  have hn (j k) : 0 ≤ D j k := ENNReal.toReal_nonneg
  let R := ∑ j, ∑ k, D j k
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _
  have hB (j k) : D j k ≤ R := by
    apply (Finset.single_le_sum (f := D j) (fun i _ => hn j i) (Finset.mem_univ k)).trans
    exact Finset.single_le_sum (f := fun i => ∑ l, D i l)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _) (Finset.mem_univ j)
  obtain ⟨M,_,h⟩ := of_bound hR (fun j k => (hm j k).aemeasurable)
    (fun j k => (cell_linf_bound (hm j k)).mono fun _ hx => hx.trans (hB j k)) hs
  exact ⟨M,h⟩

end Potential

end Skew

end

end JabinWang
