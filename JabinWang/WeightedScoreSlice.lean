import JabinWang.RootRegularization

/-!
# Positivity from the weighted score growth condition

A score is specified by the integration-by-parts identity ∇p = p s.
This definition makes sense before proving positivity and is invariant
under changes on null sets. Unit mass and linear growth of the weighted
moments imply a positive lower bound on the whole torus.
-/

namespace JabinWang.Inviscid
open MeasureTheory FirstOrder

variable {d : ℕ} {p v : Cell d → ℝ} {M c : ℝ}

/-- The spatial score is a logarithmic derivative with respect to the density law. -/
def WeightedScoreSlice (v : Cell d → ℝ) (M : ℝ) : Prop :=
  ∃ s, TorusW11 v (fun j x => v x * s j x) ∧ ScoreGrowth (law v) s M

theorem WeightedScoreSlice.identify (h : WeightedScoreSlice v M)
    (hp : CellLipschitz p) (he : p =ᵐ[volume] v) :
    ∃ s, ScoreGrowth (law p) s M ∧
      ∀ j, ∀ᵐ x ∂torusVolume d, cellPartial j p x = p x * s j x := by
  obtain ⟨s,hw,hg⟩ := h
  have hl : law p = law v := withDensity_congr_ae
    (ae_restrict_of_ae (he.fun_comp ENNReal.ofReal))
  refine ⟨s, hl.symm ▸ hg, fun j => ae_restrict_of_ae ?_⟩
  have hd := (hw.cover_partial j).congr he (ae_eq_refl _)
  have hu := (hp.w11.cover_partial j).unique_ae hd hp.w11.locally_integrable
    (hp.w11.local_grad j) (hw.local_grad j)
  exact hu.trans (he.symm.mul (ae_eq_refl _))

theorem WeightedScoreSlice.lower (h : WeightedScoreSlice v M)
    (hp : CellLipschitz p) (he : p =ᵐ[volume] v) (h0 : ∀ x, 0 ≤ p x)
    (hm : (∫ x, p x ∂torusVolume d) = 1) (hM : 0 ≤ M) :
    ∀ y, densityFloor d M ≤ p y := by
  obtain ⟨s,hs,hg⟩ := h.identify hp he
  obtain ⟨x,hx,hpx⟩ := hp.anchor hm
  intro y
  apply le_of_forall_pos_le_add
  intro ε hε
  exact (hp.add_const ε).floor_of_anchor hε (fun z => le_add_of_nonneg_left (h0 z))
    hM (score_shift hp h0 hε hg hM hs) hx (hpx.trans (le_add_of_nonneg_right hε.le)) y

theorem WeightedScoreSlice.growth (h : WeightedScoreSlice v M)
    (hp : CellLipschitz p) (he : p =ᵐ[volume] v) (h0 : ∀ x, 0 < p x) :
    ScoreGrowth (law p) (spatialScore p) M := by
  obtain ⟨s,hs,hg⟩ := h.identify hp he
  have ht : scoreSum s =ᵐ[law p] scoreSum (spatialScore p) := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_all_iff.mpr hg] with x hx
    exact Finset.sum_congr rfl fun j _ => by
      rw [spatialScore, hx j, mul_div_cancel_left₀ _ (h0 x).ne']
  intro n hn
  obtain ⟨hi,hb⟩ := hs n hn
  exact ⟨hi.ae_eq ht, (congrArg ENNReal.toReal (eLpNorm_congr_ae ht.symm)).le.trans hb⟩

end JabinWang.Inviscid
