import JabinWang.JFA.KernelTransfer

/-!
# JFA 2016 on Euclidean phase space with an L∞ interaction kernel

The statements use the essential norm. Every equation is given in
second-order distributional form with probability traces. The limiting
entropy and the marginal bounds are uniform over the closed interval.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] [NoAtoms dx]
  {q : ℝ → Phase V → ℝ} {k : V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ t : ℝ} (hk : MemLp k ∞ dx)
  (hq : VlasovReference (dx.prod dv) (convolutionForce k) e q X S σ T δ θ)

include hk hq

section Vlasov
variable {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
  (h : VlasovData (dx.prod dv) (convolutionForce k) e p U σ T)
include h

/-- Theorem 1. The explicit coefficient is valid without a small-entropy
bootstrap. The conclusion is an inequality in the extended nonnegative reals. -/
theorem theorem1_ae (ht : t ∈ Icc 0 T) :
    densityKL (dx.prod dv) (p t) (q t) ≤
      ENNReal.ofReal (Real.exp ((32 * Real.exp 1 ^ 2 / δ) * (eLpNorm k ∞ dx).toReal *
        (1 + Real.log θ) * t)) * densityKL (dx.prod dv) (p 0) (q 0) := by
  obtain ⟨l,hl,_,hb⟩ := bounded_version hk
  rw [← rate_eq]
  exact theorem1_pde hb (hq.change_force hl.symm) (h.change_force hl.symm) ht

/-- Weak-strong uniqueness for an arbitrary representative of the kernel. -/
theorem uniqueness_ae (h0 : p 0 =ᵐ[dx.prod dv] q 0) :
    ∀ t ∈ Icc 0 T, p t =ᵐ[dx.prod dv] q t := by
  obtain ⟨l,hl,_,hb⟩ := bounded_version hk
  exact uniqueness_pde hb (hq.change_force hl.symm) (h.change_force hl.symm) h0

end Vlasov

/-- Quantitative finite particle comparison when the diffusion coefficients
coincide. The force at zero is arbitrary since the drift omits the diagonal. -/
theorem theorem2_finite_ae {N : ℕ} {p : ℝ → (Fin N → Phase V) → ℝ}
    {U : ℝ → (Fin N → Phase V) → Fin N → V} (hn : 0 < N)
    (h : LiouvilleData (dx.prod dv) (convolutionForce k) e p U σ T)
    (h0 : particleKL (dx.prod dv) (p 0) (q 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    particleKL (dx.prod dv) (p t) (q t) ≠ ∞ ∧
      (particleKL (dx.prod dv) (p t) (q t)).toReal + 2 / N ≤
        Real.exp (rate (eLpNorm k ∞ dx).toReal δ θ * t) *
        ((particleKL (dx.prod dv) (p 0) (q 0)).toReal + 2 / N) := by
  obtain ⟨l,hl,hz,hb⟩ := bounded_version hk
  exact theorem2_pde_finite hb (hq.change_force hl.symm) (fun x => by rw [sub_self,hz])
    hn (h.change_force hl.symm) h0 ht

section Limit
variable {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
  {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}
  (h : ∀ᶠ N in atTop, LiouvilleData (dx.prod dv) (convolutionForce k) e (p N) (U N) (τ N) T)
  (ht : Tendsto τ atTop (𝓝 σ))
  (h0 : Tendsto (fun N => particleKL (dx.prod dv) (p N 0) (q 0)) atTop (𝓝 0))

include h ht h0

/-- Theorem 2. A uniform moment of order 2k and polynomial growth of the
velocity score of order k suffice in the vanishing diffusion case. -/
theorem theorem2_ae (hvan : σ = 0 → VanishingData (dx.prod dv) p S T) :
    Chaos (dx.prod dv) p q T := by
  obtain ⟨l,hl,hz,hb⟩ := bounded_version hk
  exact theorem2_pde hb (hq.change_force hl.symm) (fun x => by rw [sub_self,hz])
    (h.mono fun _ hN => hN.change_force hl.symm) ht h0 hvan

omit ht in
/-- In particular the deterministic system needs no moment growth
hypothesis on the reference score. -/
theorem theorem2_equal_ae (he : ∀ᶠ N in atTop, τ N = σ) :
    Chaos (dx.prod dv) p q T := by
  obtain ⟨l,hl,hz,hb⟩ := bounded_version hk
  have hr := hq.change_force hl.symm
  refine theorem2_equal hb (fun x => by rw [sub_self,hz]) (hr.strong hb)
    (hr.continuity hb) hr.mass hr.exponential (U := U) ?_
    (h.mono fun _ hN => hN.entropy) h0 he
  filter_upwards [h,eventually_gt_atTop 0] with N hN hn
  exact (hN.change_force hl.symm).weak hb hr.positive.le hn

end Limit
end
end JabinWang.JFA
