import JabinWang.MomentPotential

/-!
# Uniform integrability of critical currents along the selected populations
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s δ : ℝ} {v : Population N d T}

namespace MomentControl

variable {P : Initial N d} {k : Cell d → ℝ}

/-- A uniform form bound is sufficient here. The error only has to
vanish in L¹ on the cell. First fix R using the shifted entropy of
the initial law. Only then take the external approximation limit. -/
theorem uniform {u : ℕ → Cell d → ℝ} (P : Initial N d) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hC : 0 < C) (hu : ∀ n, FormBound (u n) C) (hm : ∀ n, Measurable (u n))
    (hl : Tendsto (fun n => ∫ x, ‖u n x‖ ∂torusVolume d) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : Population N d T, MomentControl P δ v → ∀ i : Fin N,
      Integrable (fun z => u n (z.2 i)) (law v T) ∧
        (∫ z, ‖u n (z.2 i)‖ ∂law v T) ≤ ε := by
  have ht : Tendsto (fun R => C * (P.shifted R / δ)) atTop (𝓝 0) := by
    simpa only [zero_div,mul_zero] using (P.shifted_limit.div_const δ).const_mul C
  obtain ⟨R,hR,hb⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hs : Tendsto (fun n => R * T * (∫ x, ‖u n x‖ ∂torusVolume d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl.const_mul (R*T)
  filter_upwards [hs.eventually (gt_mem_nhds (half_pos hε))] with n hn
  intro v hv i
  obtain ⟨hi,he⟩ := estimate hv hδ hT hR hC (hu n) (hm n) i
  refine ⟨hi,he.trans ?_⟩
  exact (add_le_add hn.le hb.le).trans_eq (add_halves ε)

/-- A fixed integrable coefficient with a form bound has uniformly
vanishing tails under the particle laws. -/
theorem tails (P : Initial N d) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hk : FormMultiplier k) (hm : Measurable k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : Population N d T, MomentControl P δ v → ∀ i : Fin N,
      (∫ z, ‖k (z.2 i) - truncate k n (z.2 i)‖ ∂law v T) ≤ ε := by
  obtain ⟨C,hC⟩ := hk
  have ht (n) : FormBound (fun x => k x - truncate k n x) (C + 1) := by
    refine (hC.bound (le_add_of_nonneg_right zero_le_one)).mono
      (hm.sub (truncate_measurable hm n)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    unfold truncate
    split <;> simp
  filter_upwards [uniform P hδ hT (add_pos_of_nonneg_of_pos hC.nonneg one_pos) ht
    (fun n => hm.sub (truncate_measurable hm n)) (truncate_tail hm hC.integrable) hε]
    with n hn using fun v hv i => (hn v hv i).2

end MomentControl

end

end Existence

end JabinWang
