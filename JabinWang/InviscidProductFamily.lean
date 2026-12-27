import JabinWang.InviscidProductSolutions
import JabinWang.InviscidStability
import JabinWang.InviscidProductRates

/-!
# Product initial laws and the zero diffusion limit for both classes in Theorem 2
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

namespace Inviscid

variable {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
  {A L M U G R M' U' G' : ℝ}
  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

variable {p : ℝ → (Fin N → Cell d) → ℝ}
  {W : Fin N → ℝ × (Fin N → Cell d) → E}

/-- The constructed laws satisfy the weak equation with ordinary pair
integrals, and all closed entropy inequalities hold at every time. -/
structure ProductFlow (p : ℝ → (Fin N → Cell d) → ℝ)
    (W : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (A L τ T : ℝ) (a : Cell d → ℝ) : Prop where
  solution : FunctionEntropySolution p W e F f K D τ T
  closed : ClosedFlow p p W e F f K D A L τ T
  limit : JointLimit p p T
  initial : p 0 =ᵐ[jointVolume N d] productDensity N a
  symmetric : ∀ t ∈ Icc 0 T, ExchangeableDensity (torusVolume d) (p t)

theorem EssentialKernel.product (h : EssentialKernel K D A L) (hd : 0 < d)
    (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ) (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hu : ReferenceVersion r u T c) :
    ∃ p W, ProductFlow (N := N) p W e F f K D A L τ T (r 0) := by
  obtain ⟨hn,hm,hi⟩ := hu.initial_product hT.le N
  have hf := (hu.finite_iff hT.le hN hn hm).mp (hi.trans_ne ENNReal.zero_ne_top)
  obtain ⟨p,W,hp,ha,hl,hc,hs⟩ := h.solution hd hN hT hτ e hF hb hn hm hf
  exact ⟨p,W,hp,hc,hl,ha,hs (productDensity_exchangeable _ _ _)⟩

theorem ProductFlow.initial_kl (h : ProductFlow p W e F f K D A L τ T (r 0))
    (hu : ReferenceVersion r u T c) (hT : 0 ≤ T) :
    particleKL (torusVolume d) (p 0) (r 0) = 0 :=
  (particleKL_congr h.initial (ae_eq_refl _)).trans (hu.initial_product hT N).2.2

theorem ProductFlow.rates (h : ProductFlow p W e F f K D A L τ T (r 0))
    (hN : 0 < N) (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hR : 0 ≤ A + L)
    (hu : ClosedFamily r u e F f K D A L c M U G σ T) :
    ProductEstimates p u T (uniformConstant M (A + L) T) (errorScale N σ τ) := by
  have hb := hu.bounds hN hτ h.closed
  have h0 := hb.initial.trans (h.initial_kl hu.reference hT)
  exact ProductEstimates.of_interval hN h.limit h.symmetric (fun _ ht => hu.reference.pos ht)
    (fun _ ht => hu.reference.measurable ht) (fun _ ht => (hu.reference.density _ ht).2)
    (uniformConstant_pos hM hR hT).le (le_add_of_nonneg_right (abs_nonneg _))
    (linear_bound hN hM hR h0 hb.linear)

/-- The two scales are independent. Neither particle diffusion nor a ratio
of the diffusion error to 1/N is required to be bounded away from zero. -/
theorem ClosedFamily.product_limit (e : OrthonormalBasis (Fin d) ℝ E)
    (hu : ClosedFamily r u e F f K D A L c M U G σ T)
    (hd : 0 < d) (hT : 0 < T) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hk : EssentialKernel K D A L) (hpos : ∀ N, 0 < N → 0 < ν N)
    (hν : Tendsto ν atTop (𝓝 σ)) :
    ∃ (ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
      (w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E),
      (∀ N, 0 < N → ProductFlow (ρ N) (w N) e F f K D A L (ν N) T (r 0) ∧
        ProductEstimates (ρ N) u T (uniformConstant M (A + L) T) (errorScale N σ (ν N))) ∧
      Tendsto (fun N => intervalKL (ρ N) u T) atTop (𝓝 0) ∧
      Tendsto (fun N => intervalEmpiricalRisk (ρ N) u T) atTop (𝓝 0) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) * errorScale N σ (ν N)) atTop (𝓝 0) →
        Tendsto (fun N => intervalMarginalError (m N) (ρ N) u T) atTop (𝓝 0) := by
  choose! p W hp using fun N (hn : 0 < N) => hk.product hd hn hT (hpos N hn) e hF hb hu.reference
  have ha (N) (hn : 0 < N) := (hp N hn).rates hn hT.le (hpos N hn).le hM
    (add_nonneg hk.nonneg hk.div_nonneg) hu
  exact ⟨p,W,fun N hn => ⟨hp N hn,ha N hn⟩, product_limits ha (errorScale_tendsto hν)⟩

/-- Construct the sequence with strictly positive viscosities τ + 1/(N+1).
The second reference and its initial law are chosen independently. -/
theorem ClosedFamily.stability (e : OrthonormalBasis (Fin d) ℝ E)
    (hu : ClosedFamily r u e F f K D A L c M' U' G' τ T)
    (hv : ClosedFamily s v e F f K D A L b M U G σ T)
    (hd : 0 < d) (hT : 0 < T) (hτ : 0 ≤ τ)
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hk : EssentialKernel K D A L) : Stability u v M U G (A + L) σ τ T := by
  let μ (N : ℕ) := τ + 1 / ((N : ℝ) + 1)
  have hμ (N : ℕ) : 0 < μ N := by unfold μ; positivity
  have hl : Tendsto μ atTop (𝓝 τ) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add τ
  choose! p W hp using fun N (hn : 0 < N) => hk.product hd hn hT (hμ N) e hF hb hu.reference
  apply hu.stability_of_particles hv hT (fun N _ => (hμ N).le) hl
    (ρ := p) (w := W) (fun N hn => (hp N hn).closed.solution.toWeakSolution)
  exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun N hn =>
    ((hp N hn).initial_kl hu.reference hT.le).symm)

end Inviscid

end JabinWang
