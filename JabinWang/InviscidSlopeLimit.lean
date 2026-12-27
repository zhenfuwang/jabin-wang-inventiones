import JabinWang.InviscidVarying
import JabinWang.InviscidMollification

/-!
# Convergence of the full odd interaction

Pairing the two orientations before passing to the limit replaces the
singular velocity by a product with a spatial difference. Only one
endpoint of each pair needs a slope bound. The corresponding majorant
is tested under the one-coordinate projection of the particle law.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter Finset
open scoped Topology

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {K : Fin d → Cell d → ℝ}
  {A t C : ℝ} {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}
  {U : ℕ → ℝ × Cell d → ℝ} {a : ℝ × Cell d → ℝ}

def SlopeControl (g : ℝ → Fin d → Cell d → ℝ) (a : ℝ × Cell d → ℝ) : Prop :=
  ∀ᵐ z ∂cellTimeVolume d, 0 ≤ a z ∧
    ∀ y j, |g z.1 j z.2 - g z.1 j y| ≤ a z * ‖torusPoint (z.2 - y)‖

def SlopeLimit (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (U : ℕ → ℝ × Cell d → ℝ) (a : ℝ × Cell d → ℝ) (t : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N,
    LpApproximation ((particleLaw (jointVolume N d) ρ s).map (timePosition i)) 1 U a

noncomputable def orientedSum (K : Fin d → Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (i l : Fin N) (z : ℝ × (Fin N → Cell d)) :=
  symPair (pairField K 0 (g z.1)) (z.2 i) (z.2 l)

theorem orientedSum_measurable (hk : ∀ j, Measurable (K j))
    (h : RegularGradient g C t) (i l : Fin N) : Measurable (orientedSum K g i l) := by
  have hm (i l : Fin N) (j : Fin d) : Measurable (fun z : ℝ × (Fin N → Cell d) =>
      K j (z.2 i - z.2 l) * g z.1 j (z.2 i)) :=
    ((hk j).comp (by fun_prop : Measurable (fun z : ℝ × (Fin N → Cell d) =>
      z.2 i - z.2 l))).mul ((h.measurable j).comp (timePosition_measurable i))
  unfold orientedSum symPair pairField
  simp only [Pi.zero_apply, add_zero]
  exact ((Finset.measurable_sum _ (fun j _ => hm i l j)).add
    (Finset.measurable_sum _ (fun j _ => hm l i j))).div_const _

theorem OddVelocity.oriented_bound (hk : OddVelocity K A) (ha : SlopeControl g a)
    {s : ℝ} (hs : s ∈ Icc 0 t) (ρ : ℝ → (Fin N → Cell d) → ℝ) (i l : Fin N) :
    ∀ᵐ z ∂particleLaw (jointVolume N d) ρ s,
      ‖orientedSum K g i l z‖ ≤ d * A * ‖(a ∘ timePosition i) z‖ := by
  filter_upwards [particleLaw_ae_cell ρ hs ((cellSlab_ac d t).ae_le ha)] with z hz
  obtain ⟨hn,hb⟩ := hz i
  rw [Function.comp_apply, Real.norm_of_nonneg hn, Real.norm_eq_abs, orientedSum]
  exact (hk.sym_bound (D := 0) (L := 0) (fun _ => by simp) hn hb (z.2 l)).trans_eq (add_zero _)

theorem OddVelocity.pair_limit (hk : OddVelocity K A) (hm : ∀ j, Measurable (K j))
    (h : GradientLimit u g C t) (hu : ∀ n, SlopeControl (u n) (U n)) (ha : SlopeControl g a)
    (hU : SlopeLimit ρ U a t) : PairLimit ρ K u g t := by
  filter_upwards [hU, ae_restrict_mem measurableSet_Icc] with s hi hs
  let μ := particleLaw (jointVolume N d) ρ s
  have hv (i l : Fin N) : IntegralLimit μ (fun n => orientedSum K (u n) i l)
      (orientedSum K g i l) := by
    refine IntegralLimit.varying (pullback_approximation (timePosition_measurable i) (hi i))
      (mul_nonneg (Nat.cast_nonneg _) hk.nonneg)
      (fun n => (orientedSum_measurable hm (h.seq n) i l).aestronglyMeasurable)
      (fun n => hk.oriented_bound (hu n) hs ρ i l) (hk.oriented_bound ha hs ρ i l) ?_
    filter_upwards [particleLaw_ae_cell ρ hs h.tendsto] with z hz
    simp only [orientedSum, hk.sym_eq, Pi.zero_apply, add_zero]
    exact (tendsto_finset_sum univ fun j _ =>
      tendsto_const_nhds.mul ((hz i j).sub (hz l j))).div_const _
  have hr (i : Fin N) := IntegralLimit.sum (U := fun l n => orientedSum K (u n) i l)
    (A := fun l => orientedSum K g i l) (hv i)
  have ht := IntegralLimit.sum (U := fun i n z => ∑ l, orientedSum K (u n) i l z)
    (A := fun i z => ∑ l, orientedSum K g i l z) hr
  have he (v : ℝ → Fin d → Cell d → ℝ) (z : ℝ × (Fin N → Cell d)) :
      (∑ i, ∑ l, orientedSum K v i l z) / N = pairTest K v z := by
    exact congrArg (· / (N : ℝ)) (pairSum_symPair (pairField K 0 (v z.1)) z.2)
  simpa only [he] using ht.div_const N

end JabinWang.Inviscid
