import JabinWang.GreenPotential

/-!
# Uniform absorption of powers below a fixed order
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

/-- The constants are uniform in both the regularization scale and
the point of evaluation. -/
def LowerOrder (s : ℝ) (f : ℝ → Cell m → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ y,
    f δ y ≤ C + ε * barrier δ s y

namespace LowerOrder

variable {f g : ℝ → Cell m → ℝ}

theorem mono (h : LowerOrder s f)
    (he : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ y, g δ y ≤ f δ y) : LowerOrder s g := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := h ε hε
  exact ⟨C,hC,fun δ hδ y => (he δ hδ y).trans (hb δ hδ y)⟩

theorem bounded (s : ℝ) (C : ℝ)
    (h : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ y, f δ y ≤ C) : LowerOrder s f :=
  fun _ hε => ⟨max 0 C,le_max_left _ _,fun δ hδ y =>
    ((h δ hδ y).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (barrier_pos hδ.1 _ _).le))⟩

theorem add (h : LowerOrder s f) (h' : LowerOrder s g) :
    LowerOrder s (fun δ y => f δ y + g δ y) := by
  intro ε hε
  obtain ⟨A,hA,ha⟩ := h _ (half_pos hε)
  obtain ⟨B,hB,hb⟩ := h' _ (half_pos hε)
  refine ⟨A+B,add_nonneg hA hB,fun δ hδ y => (add_le_add (ha δ hδ y) (hb δ hδ y)).trans_eq ?_⟩
  ring

theorem scale (h : LowerOrder s f) (hA : 0 ≤ A) :
    LowerOrder s (fun δ y => A * f δ y) := by
  rcases hA.eq_or_lt with rfl|ha
  · exact bounded s 0 fun _ _ _ => (zero_mul _).le
  intro ε hε
  obtain ⟨B,hB,hb⟩ := h _ (div_pos hε ha)
  refine ⟨A*B,mul_nonneg ha.le hB,fun δ hδ y =>
    (mul_le_mul_of_nonneg_left (hb δ hδ y) ha.le).trans_eq ?_⟩
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ ha.ne']

theorem power (m : ℕ) (ht : t < s) : LowerOrder (m := m) s (fun δ => barrier δ t) := by
  rcases le_or_gt t 0 with hn|hn
  · exact bounded s ((ceiling m)^(-t)) fun δ hδ y =>
      rpow_le_rpow (shifted_pos hδ.1 _).le (shifted_le hδ y) (neg_nonneg.mpr hn)
  intro ε hε
  have hb := sub_pos.mpr ht
  have hv : Tendsto (fun x : ℝ => x ^ (s-t)) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_rpow hb.ne'] using
      (continuousAt_id.rpow_const (Or.inr hb.le) : ContinuousAt (fun x : ℝ => x ^ (s-t)) 0).tendsto
  have hw : ∀ᶠ x in 𝓝[>] (0:ℝ), x^(s-t) < ε :=
    (hv.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
  obtain ⟨r,hr,he⟩ := (eventually_mem_nhdsWithin.and hw).exists
  change 0 < r at hr
  refine ⟨r ^ (-t),rpow_nonneg hr.le _,fun δ hδ y => ?_⟩
  have h := shifted_pos hδ.1 y
  rcases le_total r (shifted δ y) with hy|hy
  · exact (rpow_le_rpow_of_nonpos hr hy (neg_nonpos.mpr hn.le)).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (barrier_pos hδ.1 s y).le))
  refine le_add_of_nonneg_of_le (rpow_nonneg hr.le _) ?_
  have he' : (shifted δ y) ^ (s-t) ≤ ε :=
    (rpow_le_rpow h.le hy hb.le).trans (le_of_lt he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (barrier_pos hδ.1 s y).le)
  unfold barrier
  rw [← rpow_add h,show s-t + -s = -t by ring]

end LowerOrder

end Shear.Green

end

end JabinWang
