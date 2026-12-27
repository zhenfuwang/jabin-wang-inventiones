import JabinWang.InviscidLogGradient
import JabinWang.Lemma5

/-!
# From a weak logarithmic Hessian to the score in Theorem 2

The Hessian is supplied on almost every time slice. All its entries
are distributional derivatives. No continuity or joint measurability
of the supplied spatial derivatives is used.
-/

namespace JabinWang.Inviscid
open MeasureTheory FirstOrder Morrey Finset

variable {d : ℕ} {v u : Cell d → ℝ} {s g : Fin d → Cell d → ℝ}
  {H : Fin d → Fin d → Cell d → ℝ} {c B C M : ℝ}

noncomputable def hessSize (H : Fin d → Fin d → Cell d → ℝ) (x : Cell d) :=
  ∑ j, ∑ i, |H j i x|

def LogHessianSlice (v : Cell d → ℝ) (M : ℝ) : Prop :=
  ∃ s H, TorusW11 (fun x => Real.log (v x)) s ∧
    (∀ j, TorusW11 (s j) (H j)) ∧ LpGrowth (law v) (hessSize H) M

theorem hessSize_periodic (h : ∀ j, TorusW11 (s j) (H j)) (b : Fin d → ℤ) :
    Function.Periodic (hessSize H) (fun i => (b i : ℝ)) := by
  intro x
  simp only [hessSize, fun j i => (h j).periodic_grad i b x]

theorem entry_le_hessSize (H : Fin d → Fin d → Cell d → ℝ) (j i x) :
    |H j i x| ≤ hessSize H x := by
  calc
    _ ≤ ∑ k, |H j k x| := single_le_sum (f := fun k => |H j k x|)
      (fun _ _ => abs_nonneg _) (mem_univ i)
    _ ≤ _ := single_le_sum (f := fun a => ∑ k, |H a k x|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)

theorem hessian_field (h : ∀ j, TorusW11 (s j) (H j))
    (hg : PeriodicGrowth (hessSize H) M) : VectorField s (hessSize H) := by
  refine ⟨fun j => (h j).periodic, fun j => ⟨(h j).locally_integrable,
    hg.local_power_integrable (Nat.succ_pos d), fun i => ?_⟩⟩
  exact ⟨H j i, (h j).cover_partial i, (h j).local_grad i, ae_of_all _ fun x =>
    (entry_le_hessSize H j i x).trans (le_abs_self _)⟩

theorem LogHessianSlice.scored (h : LogHessianSlice v M) (hM : 0 ≤ M)
    (hr : RegularSlice u g c C) (hc : 0 < c) (hb : ∀ x, u x ≤ B)
    (he : u =ᵐ[volume] v) (hp : ∀ b : Fin d → ℤ, Function.Periodic v (fun i => (b i : ℝ))) :
    ScoredSlice v (slopeConstant d c B M) := by
  obtain ⟨s,H,hs,hH,hg⟩ := h
  have hl : law u = law v := withDensity_congr_ae (ae_restrict_of_ae (he.fun_comp ENNReal.ofReal))
  rw [← hl] at hg
  have hw := hessSize_periodic hH
  have ht : PeriodicGrowth (hessSize H) (max 1 (1/c) * M) :=
    ⟨hw, mul_nonneg (zero_le_one.trans (le_max_left _ _)) hM,
      hg.of_measure_bound (le_max_left _ _) (volume_le_law hc hr.lower)⟩
  have hf := hessian_field hH ht
  refine ⟨fun j => representative (s j), fun j => (hf.field j).continuous,
    hr.score_product hc hb he hp ?_, hl ▸ lemma5_growth hf hw hM hg hc hr.lower hb⟩
  exact hs.congr_ae (ae_eq_refl _) hs.periodic (fun j => (hf.field j).agree.symm)
    (fun j b => representative_periodic (hs.periodic_grad j b))

end JabinWang.Inviscid
