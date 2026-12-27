import JabinWang.IntegralBalance
import JabinWang.EndpointSolution

/-!
# Absolute continuity and the derivative in the moving weak equation

For the selected particle law the time derivative of any smooth moving
pairing is the sum of its time, drift and diffusion terms. The almost
everywhere derivative on the full interval uses only shorter intervals.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def particlePairing (q : ℝ → (Fin N → Cell d) → ℝ)
    (φ : ℝ × (Fin N → Cell d) → ℝ) (s : ℝ) : ℝ :=
  ∫ x, q s x * φ (s, x) ∂Measure.pi fun _ => torusVolume d

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {s t σN : ℝ} {φ : ℝ × (Fin N → Cell d) → ℝ}

theorem EndpointSolution.balance (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F)
    (h : EndpointSolution ρ q w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hs : s ∈ Icc 0 t) (hi : s = t → ParticleCurrent ρ F t) (hφ : MovingConfiguration φ) :
    IntegralBalance (particlePairing q φ) (particleRate q e F κ σN φ) s := by
  have hv := h.version
  have hq0 := hv.initial_absolute.symm.trans_ne h0
  have hb := h.solution.interior ht hσ e hk hd hF hq0
  have hiq : ParticleCurrent q F s := by
    rcases hs.2.eq_or_lt with he | he
    · subst s
      exact (hv.current_iff le_rfl).mp (hi rfl)
    have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
      simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
    exact hb.testing.current_before e.orthonormal hn hF ⟨hs.1, he⟩
  have hf := (h.solution.finiteAt hq0 s hs).fisher
  obtain ⟨_, _, _, hrate, _⟩ := hb.testing.rate_at (σN := σN) hs hf e.orthonormal
    (kernelSplit_chosen hk hd) hiq hφ
  obtain ⟨_, htr⟩ := h.traces
  refine ⟨hrate, fun u hu => ?_⟩
  have hsub : uIcc 0 u ⊆ uIcc 0 s := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hu)
  exact (hv.closed htr).moving_balance (Icc_subset_Icc_right hs.2 hu) hφ
    (hrate.mono_set hsub) (hb.equation φ hφ)

/-- Absolute continuity on every shorter interval, with the derivative
specified almost everywhere on the whole interval. -/
theorem EndpointSolution.moving (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F)
    (h : EndpointSolution ρ q w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hφ : MovingConfiguration φ) :
    (∀ s ∈ Ico 0 t, AbsolutelyContinuousOnInterval (particlePairing q φ) 0 s) ∧
    (∀ᵐ u ∂volume.restrict (Icc 0 t),
      HasDerivAt (particlePairing q φ) (particleRate q e F κ σN φ u) u) ∧
    (ParticleCurrent ρ F t → AbsolutelyContinuousOnInterval (particlePairing q φ) 0 t) := by
  have hb (s) (hs : s ∈ Ico 0 t) :=
    h.balance ht hσ e hk hd hF h0 (Ico_subset_Icc_self hs) (fun he => (hs.2.ne he).elim) hφ
  exact ⟨fun s hs => (hb s hs).ac hs.1,
    ae_Icc_of_interior fun s hs => (hb s ⟨hs.1.le, hs.2⟩).ae_derivative, fun hi =>
      (h.balance ht hσ e hk hd hF h0 (right_mem_Icc.mpr ht.le) (fun _ => hi) hφ).ac ht.le⟩

end JabinWang
