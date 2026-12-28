import JabinWang.MomentUniform
import JabinWang.ExistenceVaryingLimit

/-!
# Convergence of the current under a uniform quadratic estimate
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s δ : ℝ} {v : Population N d T}

variable {U : Ultrafilter ℕ} {q : ℕ → Population N d T} {P : Initial N d}

/-- For a family selected by the enlarged variational problem, the
bounded approximations need only converge in L¹ on the torus, with
a common bound on the quadratic forms of their errors. -/
theorem PopulationLimit.moment_varying {u : ℕ → Cell d → ℝ} {k : Cell d → ℝ}
    {b : SpaceTime N d → ℝ} (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hc : ∀ n, MomentControl P δ (q n))
    (hb : Measurable b) (ht : MemLp b ⊤ (region N d T)) (i : Fin N)
    (hu : ∀ n, MemLp (u n) ⊤ (torusVolume d))
    (hm : ∀ n, Measurable (fun x => u n x - k x))
    (hC : 0 < C) (ha : ∀ n, FormBound (fun x => u n x - k x) C)
    (he : Tendsto (fun n => ∫ x, ‖u n x - k x‖ ∂torusVolume d) atTop (𝓝 0)) :
    Integrable (fun z => k (z.2 i) * b z) (law v T) ∧
    Tendsto (fun n => ∫ z, u n (z.2 i) * b z ∂law (q n) T) U
      (𝓝 (∫ z, k (z.2 i) * b z ∂law v T)) := by
  refine hl.varying (u := fun n z => u n (z.2 i) * b z)
    hU (fun n => ht.mul' (lift_top (hu n) i)) ?_ ?_
  · intro n
    simp only [← sub_mul]
    exact ((hm n).comp ((measurable_pi_apply i).comp measurable_snd)).mul hb
  obtain ⟨B,hB⟩ := measurable_bound ht
  let D := |B| + 1
  have hD : 0 < D := by unfold D; positivity
  have hB' : ∀ᵐ z ∂region N d T, ‖b z‖ ≤ D :=
    hB.mono fun _ h => h.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  intro ε hε
  filter_upwards [MomentControl.uniform P hδ hT hC ha hm he (div_pos hε hD)] with n hn
  intro j
  simp only [← sub_mul]
  obtain ⟨hi,hj⟩ := hn (q j) (hc j) i
  have hx : Integrable (fun z => (u n (z.2 i) - k (z.2 i)) * b z) (law (q j) T) :=
    hi.mul_of_top_left (top_law _ ht)
  refine ⟨hx,le_trans ?_ ((le_div_iff₀ hD).mp hj)⟩
  rw [← integral_mul_const]
  refine integral_mono_ae hx.norm (hi.norm.mul_const _) ?_
  filter_upwards [(law_absolutelyContinuous _).ae_le hB'] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

end

end Existence

end JabinWang
