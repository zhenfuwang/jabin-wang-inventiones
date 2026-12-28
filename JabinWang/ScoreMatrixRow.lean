import JabinWang.ScoreCoordinate
import JabinWang.ConvolutionStability
import JabinWang.InviscidPeriodicLipschitz
import JabinWang.TranslatedColumn

/-!
# Moving the singular derivative onto the reference score and particle law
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

namespace FirstOrder.Slice

theorem state (h : Slice D r c G) :
    ∃ A, RelativeFlow.State r D.grad c A := by
  have hd := h.spatial.choose_spec
  obtain ⟨R,hR⟩ := Inviscid.periodic_bound h.continuous hd.density.periodic
  exact ⟨max R G,⟨hd.w11,h.continuous,h.lower,fun j => (hd.grad j).measurable,
    fun j x => (h.gradient j x).trans (le_max_right _ _)⟩,h.positive,
    fun x => (hR x).trans (le_max_left _ _),h.mass⟩

/-- The relative coordinate identity includes the weak Hessian of the
reference. The derivative can first be moved to particle l, where the
weight is constant, and then brought back by joint translation. -/
theorem score_relative (h : Slice D r c G) (hs : ScoredLaw μ u e)
    (hil : i ≠ l) (k : Fin (d*d)) :
    RelativeCoordinate μ i l (col k) (fun z => score D r (row k) (z.2 i))
      (weight D r (fun z => z.2 i) (component u e i) k) := by
  intro ψ hψ
  have hi := hs.position i
  have hl := hs.position l
  obtain ⟨_,hq⟩ := h.slope_square hi k
  obtain ⟨C,hC⟩ := hψ.bounded
  have ht := (hs.joint.pairTranslation hil).by_parts hi.measurable hl.measurable
    (hi.integrable (col k)) (hl.integrable (col k)) (hs.displacement i l hil) hi.ac
    hψ.1.continuous.measurable hψ.2 hC (h.score_meas (row k)) (h.score_periodic _)
    (h.score_bound _) (h.slope_meas k) (h.slope_local k) (h.derivative k) hq
  rw [hs.partner hil (h.score_meas _) (h.score_periodic _) (h.score_bound _) hψ]
  refine (neg_neg _).symm.trans (congrArg Neg.neg (ht.symm.trans (integral_congr_ae ?_)))
  filter_upwards with z
  simp only [weight,slope,component]
  ring

theorem matrix_row (h : Slice D r c G) (hs : ScoredLaw μ u e)
    (hw : DiagonalPotential κ W K) (a : Fin d) (i : Fin N) :
    particleAction μ κ a i (fun z => score D r a (z.2 i)) -
      (∫ z, score D r a (z.2 i) * kernelConvolution κ a r (z.2 i) ∂μ) =
    -(∑ j, ∫ z, weight D r (fun z => z.2 i) (component u e i) (finProdFinEquiv (a,j)) z *
      fluct r (fun x y => W a j (x-y)) i z ∂μ) := by
  obtain ⟨A,hr⟩ := h.state
  have hi := hs.position i
  have ht := (hs.observed_top (h.score_meas a) (h.score_bound a) i).integrable le_top
  refine hs.potential_row hw hr a i ht
    (fun j => h.weight_integrable hi (finProdFinEquiv (a,j))) ?_ ?_
  · intro l hil j
    simpa only [row,col,Equiv.symm_apply_apply] using h.score_relative hs hil (finProdFinEquiv (a,j))
  · intro j φ hφ
    simpa only [row,col,Equiv.symm_apply_apply] using h.score_coordinate hi (finProdFinEquiv (a,j)) hφ

theorem velocity_matrix (h : Slice D r c G) (hs : ScoredLaw μ u e)
    (hw : DiagonalPotential κ W K) :
    velocityDifference μ κ r D.grad =
      -(∑ i, ∑ k, ∫ z, weight D r (fun z => z.2 i) (component u e i) k z *
        fluct r (translatedMatrix W k) i z ∂μ) / N := by
  unfold velocityDifference
  rw [← Finset.sum_neg_distrib]
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => ?_)
  rw [← finProdFinEquiv.sum_comp (g := fun k => ∫ z,
    weight D r (fun z => z.2 i) (component u e i) k z *
      fluct r (translatedMatrix W k) i z ∂μ),Fintype.sum_prod_type,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  have he (j) : translatedMatrix W (finProdFinEquiv (a,j)) = fun x y => W a j (x-y) := by
    funext x y
    simp [translatedMatrix]
  simp_rw [he]
  exact h.matrix_row hs hw a i

end FirstOrder.Slice
end JabinWang
