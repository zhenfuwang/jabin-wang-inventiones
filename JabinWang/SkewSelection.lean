import JabinWang.SkewInterior
import JabinWang.ParticleSelection
import JabinWang.Proposition1Nine

/-!
# Selecting particle laws in the presence of a skew potential
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

theorem Prepared.balance_of_current (h : Prepared A ρ w e F f κ τ T) (hT : 0 < T)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v,e j⟫|)
    (hF : StronglyMeasurable F) (hk : KernelSplit κ W U K)
    (hs : s ∈ Icc 0 T) (hc : ParticleCurrent ρ F s) : JointWeakBalance ρ s := by
  intro ψ hψ
  let φ : SpaceTime N d → ℝ := fun z => ψ z.2
  have hφ : MovingConfiguration φ := ⟨hψ.1.comp contDiff_snd,fun _ => hψ.2.1⟩
  have ha := observation_integrable h.testing hs hφ
  have hr := rate_on A h.testing hs (h.gradients hs.2) he hk hc hφ τ
  let g := rate A ρ w e F κ τ φ
  exact ⟨fun v => ∫ a in (0:ℝ)..v, g a,ha,g,hr,ae_of_all _ fun _ => rfl,
    fun _ => (h.interior hT he hn hF hk _ hφ).extend hs.1 hs.2 ha hr⟩

theorem Prepared.balance (h : Prepared A ρ w e F f κ τ T) (hT : 0 < T)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v,e j⟫|)
    (hF : StronglyMeasurable F) (hk : KernelSplit κ W U K)
    (hu : s ∈ Ioo 0 T) : JointWeakBalance ρ s :=
  h.balance_of_current hT he hn hF hk ⟨hu.1.le,hu.2.le⟩
    (h.testing.current_before he hn hF ⟨hu.1.le,hu.2⟩)

theorem Prepared.absolute_traces (hN : 0 < N) (hT : 0 < T)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Prepared A ρ w e F f κ τ T) :
    ∃ q B, ClosedTraces ρ q (fun _ _ => 1) T (fun _ => B) := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have ht := h.testing
  have hex : ∃ p, InteriorJoint ρ p T := by
    refine InteriorJoint.of_local hT fun u hus => ?_
    have hb := h.balance hT e.orthonormal hn hF.measurable (kernelSplit_chosen hk hd) hus
    exact hb.jointLimit hus.1 ht.measurable ht.nonneg
      (fun s hs => ht.mass s (Set.Icc_subset_Icc_right hus.2.le hs)) (h.uniform.restrict hus.2.le)
  obtain ⟨p, hj⟩ := hex
  obtain ⟨B, hB⟩ := h.uniform
  have ha : AEEntropyBound ρ (fun _ _ => 1) T (fun _ => B / N) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hB] with s hs he
    refine ⟨ae_of_all _ (ht.nonneg s), ht.mass s hs, ?_, ?_⟩
    · simpa [productDensity] using he.1
    · simpa [particleEntropy, normalizedRelativeEntropy, productDensity] using
        div_le_div_of_nonneg_right he.2 (Nat.cast_nonneg N)
  obtain ⟨q, hq⟩ := hj.complete hT hN (uniformTraceReference d T) continuous_const ha
  exact ⟨q, B / N, hq⟩

/-- All fields use the original weak gradient, including at the selected law.
The terminal value is recovered by essential clustering. -/
structure Selected (A : Potential d) (ρ q : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (τ T : ℝ) : Prop where
  version : ParticleVersion ρ q T
  prepared : Prepared A q w e F f κ τ T
  traces : ∃ B, ClosedTraces ρ q (fun _ _ => 1) T (fun _ => B)

theorem Solution.selection (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Solution A ρ w e F f κ τ T) (h₀ : absoluteKL (base N d) (ρ 0) ≠ ⊤) :
    ∃ q, Selected A ρ q w e F f κ τ T := by
  obtain ⟨p,hvp,hp,hm⟩ := h.toProbabilityData.version
  have ha := (h.congr hvp).prepare hT hτ e.orthonormal hk hd hF
    (hvp.initial_absolute.symm.trans_ne h₀) hp (fun s _ => hm s)
  obtain ⟨q,B,htr⟩ := ha.absolute_traces hN hT e hk hd hF
  have htq := hvp.symm.closed htr
  have hq := htq.version h.measurable
  exact ⟨q,hq,(h.congr hq).prepare hT hτ e.orthonormal hk hd hF
    (hq.initial_absolute.symm.trans_ne h₀) htq.nonneg htq.mass,B,htq⟩

theorem Selected.closed (h : Selected A ρ q w e F f κ τ T) :
    ∃ B, ClosedTraces q q (fun _ _ => 1) T (fun _ => B) := by
  obtain ⟨B,htr⟩ := h.traces
  exact ⟨B,h.version.closed htr⟩

end Skew

end

end JabinWang
