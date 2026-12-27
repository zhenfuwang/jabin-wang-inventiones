import JabinWang.InviscidPairCurrent

/-!
# The interaction term under bounded gradient convergence

For the ordinary particle formulation the kernel itself is integrable
on each relevant prefix. Keeping the complete pair sum in the limit
statement also allows a separate argument by antisymmetrization.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter Finset
open scoped Topology

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {K : Fin d → Cell d → ℝ}
  {t C : ℝ} {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

noncomputable def pairTest (K : Fin d → Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (z : ℝ × (Fin N → Cell d)) := meanInteraction (pairField K 0 (g z.1)) z.2

def PairLimit (ρ : ℝ → (Fin N → Cell d) → ℝ) (K : Fin d → Cell d → ℝ)
    (u : ℕ → ℝ → Fin d → Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) (t : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), IntegralLimit (particleLaw (jointVolume N d) ρ s)
    (fun n => pairTest K (u n)) (pairTest K g)

theorem IntegralLimit.div_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : ℕ → X → ℝ} {a : X → ℝ} (h : IntegralLimit μ v a) (c : ℝ) :
    IntegralLimit μ (fun n x => v n x / c) (fun x => a x / c) := by
  refine ⟨fun n => (h.seq n).div_const c, h.limit.div_const c, ?_⟩
  simp only [integral_div]
  exact h.tendsto.div_const c

theorem PairCurrent.limit (hk : PairCurrent ρ K t) (h : GradientLimit u g C t) :
    PairLimit ρ K u g t := by
  filter_upwards [hk, ae_restrict_mem measurableSet_Icc] with s hi hs
  let V (i l : Fin N) (j : Fin d) (v : ℝ → Fin d → Cell d → ℝ)
      (z : ℝ × (Fin N → Cell d)) := K j (z.2 i - z.2 l) * v z.1 j (z.2 i)
  have hv (i l : Fin N) (j : Fin d) : IntegralLimit (particleLaw (jointVolume N d) ρ s)
      (fun n => V i l j (u n)) (V i l j g) := by
    refine IntegralLimit.dominated (fun n => (hi i l j).aestronglyMeasurable.mul
      (((h.seq n).measurable j).comp (timePosition_measurable i)).aestronglyMeasurable)
      ((hi i l j).norm.mul_const C) ?_ ?_
    · intro n
      filter_upwards [prefix_time ρ hs.2] with z hz
      dsimp only [V]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((h.seq n).bound z.1 hz j _) (norm_nonneg _)
    · filter_upwards [particleLaw_ae_cell ρ hs h.tendsto] with z hz
      exact tendsto_const_nhds.mul (hz i j)
  have hl (i l : Fin N) := IntegralLimit.sum (U := fun j n => V i l j (u n))
    (A := fun j => V i l j g) (hv i l)
  have hr (i : Fin N) := IntegralLimit.sum (U := fun l n z => ∑ j, V i l j (u n) z)
    (A := fun l z => ∑ j, V i l j g z) (hl i)
  have ht := IntegralLimit.sum (U := fun i n z => ∑ l, ∑ j, V i l j (u n) z)
    (A := fun i z => ∑ l, ∑ j, V i l j g z) hr
  unfold pairTest meanInteraction pairSum pairField
  simpa only [Pi.zero_apply, add_zero, V] using
    ht.div_const N

end JabinWang.Inviscid
