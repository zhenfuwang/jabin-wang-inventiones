import JabinWang.JFA.IndependentLimit

/-!
# Quantitative local chaos from a single initial density

The additional hypothesis beyond Proposition 2 is one finite power
moment. It ensures finite absolute entropy of the initial law even on
unbounded phase space. The diffusion coefficient can be zero.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ ν : Measure (Phase V)} {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
    {f : Phase V → ℝ} {X G : Phase V → V} {q : ℝ → Phase V → ℝ}
    {Y : Point V → V} {S : ℝ → Phase V → V}
    {u : ∀ n : ℕ, (Fin n → Phase V) → ℝ}
    {P : ∀ n : ℕ, ℝ → (Fin n → Phase V) → ℝ}
    {U : ∀ n : ℕ, ℝ → (Fin n → Phase V) → Fin n → V}
    {K : V → V → V} {B : ∀ n : ℕ, Boundary (Fin n → Phase V)}
    {τ : ℕ → ℝ} {r σ T δ θ : ℝ}
variable {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
    [NoAtoms dx] {C : TorusCell V} {k : V → V} (e : OrthonormalBasis (Fin d) ℝ V)

/-- Independent initial conditions on Euclidean phase space.
The same global particle solutions have the finite-N bound, the
uniform entropy limit and convergence of each fixed marginal. -/
theorem independent_chaos_ae (hk : MemLp k ∞ dx)
    (hf : SobolevDatum (dx.prod dv) (dx.prod dv) f X G δ)
    (hr : 0 < r) (hi : Integrable (phaseMoment r) (lawOfDensity (dx.prod dv) f))
    (hσ : 0 ≤ σ) :
    let θ := initialIntegral (dx.prod dv) f X G δ
    let R := rate (eLpNorm k ∞ dx).toReal (δ/2) θ
    ∃ T > 0, ∃ q Y S P U,
      VlasovReference (dx.prod dv) (convolutionForce k) e q Y S σ T (δ/2) θ ∧
      ReferenceEstimates (dx.prod dv) (dx.prod dv) f X G q Y S σ T (δ/2) θ ∧
      IndependentLimit (dx.prod dv) (convolutionForce k) e f q P U σ r T R := by
  have h := hf.initial_family (τ := fun _ => σ) le_rfl hr hi (fun _ _ => hσ)
    tendsto_const_nhds
  obtain ⟨T,hT,q,Y,S,P,U,hq,hb,hp⟩ := local_chaos_ae e hk hf h
    (fun hz => Or.inl (Eventually.of_forall fun _ => hz))
  refine ⟨T,hT,q,Y,S,P,U,hq,hb,hp,?_⟩
  intro n hn t ht
  have h0 := hp.zero_initial hf.density hb.initial hn
  exact independent_error h0 (theorem2_finite_ae hk hq hn
    ((hp.solutions n hn).data T hT.le) (by rw [h0]; simp) ht)

/-- Independent initial conditions on a flat position torus. -/
theorem TorusCell.independent_chaos_ae (hk : C.Kernel dx k)
    (hp : ∀ a ∈ C.lattice, Function.Periodic f (a,0))
    (hf : SobolevDatum (C.phase dx dv) (dx.prod dv) f X G δ)
    (hr : 0 < r) (hi : Integrable (phaseMoment r) (lawOfDensity (C.phase dx dv) f))
    (hσ : 0 ≤ σ) :
    let θ := initialIntegral (C.phase dx dv) f X G δ
    let R := rate (eLpNorm k ∞ (dx.restrict C.region)).toReal (δ/2) θ
    ∃ T > 0, ∃ q Y S P U,
      C.VlasovReference dx dv (convolutionForce k) e q Y S σ T (δ/2) θ ∧
      ReferenceEstimates (C.phase dx dv) (dx.prod dv) f X G q Y S σ T (δ/2) θ ∧
      IndependentLimit (C.phase dx dv) (convolutionForce k) e f q P U σ r T R C.jointFaces := by
  have hm : C.phase dx dv ≤ dx.prod dv := by rw [C.phase_eq]; exact Measure.restrict_le_self
  have h := hf.initial_family (τ := fun _ => σ) hm hr hi (fun _ _ => hσ) tendsto_const_nhds
  obtain ⟨T,hT,q,Y,S,P,U,hq,hb,hs⟩ := TorusCell.local_chaos_ae e hk hp hf h
    (fun hz => Or.inl (Eventually.of_forall fun _ => hz))
  refine ⟨T,hT,q,Y,S,P,U,hq,hb,hs,?_⟩
  intro n hn t ht
  have h0 := hs.zero_initial hf.density ((C.phase_ac dx dv).ae_le hb.initial) hn
  exact independent_error h0 (TorusCell.theorem2_finite_ae hk hq hn
    ((hs.solutions n hn).data T hT.le) (by rw [h0]; simp) ht)


end
end JabinWang.JFA
