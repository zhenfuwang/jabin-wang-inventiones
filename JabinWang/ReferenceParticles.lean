import JabinWang.Proposition1
import JabinWang.InitialRelative

/-!
# Constructing the common particle sequence for entropy comparison
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

/-- Proposition 1 supplies one sequence for all comparisons, starting from
the prescribed initial density even if its representative has exceptional
values. The bound on F is used at this construction step. -/
theorem ReferenceVersion.product_solutions (hu : ReferenceVersion r u T c)
    (hT : 0 < T) (hτ : 0 < τ) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d)) :
    ∃ ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ,
      (∀ N, 0 < N → EntropySolution (ρ N) e F f κ τ T) ∧
      (∀ N, 0 < N → ρ N 0 =ᵐ[Measure.pi fun _ => torusVolume d] productDensity N (r 0)) ∧
      Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0) := by
  have hx (N : ℕ) (hN : 0 < N) :
      ∃ ρ : ℝ → (Fin N → Cell d) → ℝ, EntropySolution ρ e F f κ τ T ∧
        ρ 0 =ᵐ[Measure.pi fun _ => torusVolume d] productDensity N (r 0) := by
    obtain ⟨hn,hm,hi⟩ := hu.initial_product hT.le N
    have hf := (hu.finite_iff hT.le hN hn hm).mp (hi.trans_ne ENNReal.zero_ne_top)
    obtain ⟨ρ,w,hw⟩ := proposition1 hN hT hτ le_rfl e hk hd hF hb hn hm hf
    exact ⟨ρ,⟨w,hw.toCompactEntropySolution⟩,hw.initial_law⟩
  choose! ρ hρ hi using hx
  refine ⟨ρ,hρ,hi,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact ((particleKL_congr (hi N hN) (ae_eq_refl (r 0))).trans
    (hu.initial_product hT.le N).2.2).symm

end JabinWang
