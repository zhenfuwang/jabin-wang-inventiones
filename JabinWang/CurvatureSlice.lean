import JabinWang.Lemma3
import JabinWang.SectionRepresentative
import JabinWang.TorusRegularity
import JabinWang.PowerFields

/-!
# The spatial data for Lemma 3 from Sobolev representatives
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

/-- A component bound gives an auxiliary Euclidean bound. This conversion
is used only for selecting a continuous representative. -/
theorem GradientSize.of_components (hG : 0 ≤ G)
    (hg : ∀ j, ∀ᵐ x ∂torusVolume d, |g j x| ≤ G) :
    GradientSize g (Real.sqrt d * G) := by
  refine ⟨by positivity,?_⟩
  filter_upwards [ae_all_iff.mpr hg] with x hx
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (sum_le_sum fun j _ => sq_le_sq.mpr ((hx j).trans (le_abs_self _))).trans_eq (by simp)

/-- The shifted-square argument needs just one finite moment of the
Hessian. Its bound need not enter the final coefficient. -/
theorem SpatialSobolev.hessian_power (h : SpatialSobolev r D M)
    (hg : LpGrowth (torusVolume d) (hessianLength D.hess) A) :
    ∃ R, CellLp (fun x => hessianSum D x ^ 2) R := by
  let p : ℝ≥0∞ := ((d+1 : ℕ) : ℝ≥0∞) * 2
  have ht : MemLp (hessianLength D.hess) p (torusVolume d) := by
    simpa only [p,Nat.cast_mul,Nat.cast_ofNat] using (hg ((d+1)*2) (by omega)).1
  have hi (k) : MemLp (fun x => |D.hess k x|) p (torusVolume d) := by
    refine ht.mono (h.hess k).measurable.abs.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_abs,Real.norm_eq_abs]
    exact (hessianLength_entry _ _ _).trans (le_abs_self _)
  have hh : CellLpAt (hessianSum D) p (eLpNorm (hessianSum D) p (torusVolume d)).toReal := by
    refine ⟨Finset.measurable_sum _ fun k _ => (h.hess k).measurable.abs,?_,
      memLp_finset_sum univ (fun k _ => hi k),le_rfl⟩
    intro b x
    simp only [hessianSum,fun k => (h.hess k).periodic b x]
  exact ⟨_,hh.square⟩

theorem SpatialSobolev.curvature_slice (h : SpatialSobolev r D M)
    (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ r x)
    (hp : (∫ x, r x ∂torusVolume d) = 1) (hG : 0 ≤ G)
    (hb : ∀ j, ∀ᵐ x ∂torusVolume d, |D.grad j x| ≤ G)
    (hg : LpGrowth (torusVolume d) (hessianLength D.hess) A) :
    ∃ v, ∃ Q : InteractionFields (Cell d) d, v =ᵐ[volume] r ∧ (∀ j, Q.grad j =ᵐ[volume] D.grad j) ∧
      Q.hess = D.hess ∧ Slice Q v c G := by
  obtain ⟨v,_,_,hv,_,hr⟩ := (GradientSize.of_components hG hb).representative h.w11 hc hl hp
  let Q := {D with grad := fun j x => max (-G) (min G (D.grad j x))}
  have he (j) : Q.grad j =ᵐ[volume] D.grad j := by
    filter_upwards [periodic_ae_bound (h.grad j).periodic (hb j)] with x hx
    exact (show max (-G) (min G (D.grad j x)) = D.grad j x by
      rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1])
  have hq : SpatialSobolev v Q M := by
    refine ⟨h.density.congr hv hr.continuous.measurable hr.periodic,?_,h.hess,
      fun j => (h.weak.1 j).congr hv (he j),fun k => (h.weak.2 k).congr (he _) (ae_eq_refl _)⟩
    intro j
    refine (h.grad j).congr (he j) (measurable_const.max
      (measurable_const.min (h.grad j).measurable)) ?_
    intro b x
    simp only [Q,(h.grad j).periodic b x]
  exact ⟨v,Q,hv,he,rfl,hr.continuous,hc,hr.lower,hr.mass,
    fun _ _ => abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hG) (min_le_left _ _)⟩,
    ⟨M,hq⟩,h.hessian_power hg⟩
end JabinWang
