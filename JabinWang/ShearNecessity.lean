import JabinWang.ShearInverseBound
import JabinWang.ShearNonexistence

/-!
# The exact initial moment forced by the weak particle equation
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}
/-- No entropy inequality, symmetry or prescribed terminal trace is
used in the necessity direction. -/
theorem moment_of_equation (ha : 2 < a) (hd : a ≤ m) (hT : 0 < T)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hk : Parallel κ)
    (hg : Measurable g) (hl : Dominates g a) (hp : ProbabilityData ρ T)
    (h : CompactParticleEquation ρ e (field e g) κ σ T) :
    InitialMoment (ρ 0) (a - 2) := by
  have hm : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  let s := (a - 2) / 2
  have hs : 0 ≤ s := (half_pos (sub_pos.mpr ha)).le
  have heq : 2 * (s + 1) = a := by unfold s; ring
  obtain ⟨q,hv,hn,hq⟩ := hp.version
  have h' := h.congr hv
  obtain ⟨u,hu,hi⟩ := current_prefix hg hl hT e hv.measurable' hn (fun t _ => hq t) h'
  obtain ⟨η,hη,h₀⟩ := early_cutoff (le_refl _) hu.1
  have he : η 0 = 1 := (h₀ 0 ⟨le_rfl,le_rfl⟩).eq_of_nhds
  obtain ⟨C,hC⟩ := heat_barrier_bound hs (heq.trans_le hd) σ u hη.smooth
  rw [heq] at hC
  have hq₀ : Measurable (q 0) :=
    hv.measurable'.comp (measurable_const.prodMk measurable_id)
  rw [show a - 2 = 2 * s by unfold s; ring]
  refine InitialMoment.congr (p := q 0) ?_ hv.initial.symm
  intro i
  let μ := particleLaw (base N m) q u
  have hi' := (hi i).const_mul C
  refine (barrier_fatou hm hs (observe i).continuous.measurable
    ((observe_preserving m i).quasiMeasurePreserving.ae (radius_regular hm))
    hq₀ (ae_of_all _ (hn 0))
    (B := ∫ z, C * power a (observe i z.2) ∂μ) ?_).1
  intro δ hδ
  have hδ' := barrier_test m hδ.1 s
  refine ⟨pairing_integrable (integrable_of_integral_eq_one (hq 0)) i hδ',?_⟩
  rw [weak_heat e.orthonormal hk h' hu.2.le hη he hδ']
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi' ?_
  filter_upwards [observe_ae q u i (radius_regular hm),particleLaw_time _ q u] with z hy ht
  exact hC δ hδ.1 _ hy.1 hy.2 _ ht

theorem no_flow_of_moment (ha : 2 < a) (hd : a ≤ m)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hk : Parallel κ)
    (hg : Measurable g) (hl : Dominates g a) (hi : ¬ InitialMoment p (a - 2)) :
    NoFlow e (field e g) κ p := by
  intro T hT σ ρ h₀ hp h
  exact hi ((moment_of_equation ha hd hT e hk hg hl hp h).congr h₀)

end

end Shear

end JabinWang
