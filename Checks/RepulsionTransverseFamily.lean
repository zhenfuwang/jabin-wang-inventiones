import Checks.RepulsionUnique
import Checks.RepulsionChaos
import Checks.RepulsionMatched

/-!
# Arbitrary sequences of weak solutions with changing perturbations
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}


open PeriodicFlow

variable {j : Fin d} {F : Cell d → E} {τ : KernelDistribution d}
  {μ ν : ℝ → (Fin N → Cell d) → ℝ} {v : Fin N → ℝ × (Fin N → Cell d) → E}

open Filter
open scoped Topology

variable {m : ℕ → ℕ} {t u : ℕ → ℝ}
  {P Q R : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}
  {e : OrthonormalBasis (Fin d) ℝ E}

/-- The external field and the transverse kernel may vary with the
particle count. No estimate uniform in their size is imposed. -/
def TransverseFamily (e : OrthonormalBasis (Fin d) ℝ E) (j : Fin d)
    (P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ) (σ : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ N, 0 < N → ∃ F τ, Transverse j e F τ ∧
    EntropySolution (P N) e F 0 (interaction j + τ) σ (t N) ∧
    P N 0 =ᵐ[base N d] fun _ => 1

theorem TransverseFamily.smooth (h : TransverseFamily e j P σ t)
    (ht : ∀ N, 0 < N → 0 < t N) (hσ : 0 < σ) :
    ∃ (R : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
      (W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E),
      (∀ N, 0 < N →
        Proposition1Solution (fun _ => 1) (R N) (W N) e 0 0 (interaction j) σ σ (t N)) ∧
      (∀ N, 0 < N → JointLimit (P N) (R N) (t N)) ∧
      (∀ N, 0 < N → ParticleVersion (P N) (R N) (t N)) := by
  choose! R W hs using fun N hn => existence j (ht N hn) hσ e hn
  have hv (N : ℕ) (hn : 0 < N) :
      JointLimit (P N) (R N) (t N) ∧ ParticleVersion (P N) (R N) (t N) := by
    obtain ⟨F,τ,ha,⟨w,hw⟩,hi⟩ := h N hn
    have hp := (ha.solution e hn (ht N hn) hσ (hs N hn)).1
    have he := ha.identifies e hn (ht N hn) hσ hp hw hi
    exact ⟨he.limit,he.version⟩
  exact ⟨R,W,hs,fun _ hn => (hv _ hn).1,fun _ hn => (hv _ hn).2⟩

theorem TransverseFamily.essential_iff (h : TransverseFamily e j P σ t)
    (ht : ∀ N, 0 < N → 0 < t N) (hσ : 0 < σ)
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    Tendsto (fun N => essentialMarginalError (m N) (P N) (fun _ _ => 1) (t N))
      atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ) / N * (min (t N) 1)^2) atTop (𝓝 0) := by
  obtain ⟨R,W,hp,_,hv⟩ := h.smooth ht hσ
  refine Iff.trans (tendsto_congr' ?_) (interval_iff e.orthonormal hσ hp
    ((eventually_gt_atTop 0).mono fun N hn => (ht N hn).le) hm).2
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (hv N hn).essential_error le_rfl _ _

theorem TransverseFamily.trace_iff (h : TransverseFamily e j P σ t)
    (ht : ∀ N, 0 < N → 0 < t N) (hσ : 0 < σ)
    (hq : ∀ N, 0 < N → JointLimit (P N) (Q N) (t N))
    (hu : ∀ᶠ N in atTop, u N ∈ Icc 0 (t N))
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    Tendsto (fun N => marginalError (torusVolume d) (m N) (Q N (u N)) (fun _ => 1))
      atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ) / N * (min (u N) 1)^2) atTop (𝓝 0) := by
  obtain ⟨R,W,hp,hv,_⟩ := h.smooth ht hσ
  refine Iff.trans (tendsto_congr' ?_) (slice_iff e.orthonormal hσ hp hu hm)
  filter_upwards [eventually_gt_atTop 0,hu] with N hn hs
  exact marginalError_congr _ ((hq N hn).unique (hv N hn) (ht N hn) _ hs) (ae_eq_refl _)

theorem TransverseFamily.interval_iff (h : TransverseFamily e j P σ t)
    (ht : ∀ N, 0 < N → 0 < t N) (hσ : 0 < σ)
    (hq : ∀ N, 0 < N → JointLimit (P N) (Q N) (t N))
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    Tendsto (fun N => intervalMarginalError (m N) (Q N) (fun _ _ => 1) (t N))
      atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ) / N * (min (t N) 1)^2) atTop (𝓝 0) := by
  obtain ⟨R,W,hp,hv,_⟩ := h.smooth ht hσ
  refine Iff.trans (tendsto_congr' ?_) (Repulsion.interval_iff e.orthonormal hσ hp
    ((eventually_gt_atTop 0).mono fun N hn => (ht N hn).le) hm).1
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact interval_error_congr ((hq N hn).unique (hv N hn) (ht N hn)) _ _

/-- Fixed positive time and fixed observation order. The same obstruction
to an o(1/N) error holds for the input laws in essential supremum and
for the identified trace at the chosen time. -/
theorem TransverseFamily.not_little_o (h : TransverseFamily e j P σ (fun _ => T))
    (hσ : 0 < σ) (hs : s ∈ Ioc 0 T)
    (hq : ∀ N, 0 < N → JointLimit (P N) (Q N) T) {k : ℕ} (hk : 1 < k) :
    (¬ Tendsto (fun N : ℕ => (N : ℝ≥0∞) *
      marginalError (torusVolume d) k (Q N s) (fun _ => 1)) atTop (𝓝 0)) ∧
    (¬ Tendsto (fun N : ℕ => (N : ℝ≥0∞) *
      essentialMarginalError k (P N) (fun _ _ => 1) T) atTop (𝓝 0)) := by
  have ht := hs.1.trans_le hs.2
  obtain ⟨R,W,hp,hv,ha⟩ := h.smooth (fun _ _ => ht) hσ
  have hn := fixed_not_little_o e.orthonormal hσ hs hp hk
  have hu := Ioc_subset_Icc_self hs
  constructor
  · intro hw
    apply hn
    refine hw.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact congrArg ((N : ℝ≥0∞) * ·) (marginalError_congr k
      ((hq N hN).unique (hv N hN) ht _ hu) (ae_eq_refl _))
  · intro hw
    apply hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [(ha N hN).essential_error le_rfl,← interval_eq_essential (hp N hN)]
    gcongr
    exact le_iSup₂_of_le s hu le_rfl

end Checks.Repulsion

end JabinWang
