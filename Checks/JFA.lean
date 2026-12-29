import JabinWang.JFA

/-!
# Regression checks for the kinetic fluctuation

The one-particle drift is zero but the mean force still contributes.
A label that occurs once in each word survives the ordinary double
centering test and is removed by the kinetic cancellation.
-/

namespace JabinWang.Checks.JFA

open JabinWang.JFA MeasureTheory
open scoped RealInnerProductSpace

example : (rightWords (fun _ : Fin 2 => (0 : Fin 3))).card = 3 := by decide

example : Compatible (![0,1] : MultiIndex 2 2) ![1,0] := by decide

example : (![0,1] : MultiIndex 2 2) ∉ effective 2 2 := by decide

variable {X Z V : Type*} [MeasurableSpace Z] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {μ : Measure Z} {π : Z → X} {K : X → X → V} {S : Z → V}

example (h0 : ∀ x, K x x = 0) (z : Fin 1 → Z) :
    remainder μ π K S z = -⟪S (z 0), field μ π K (π (z 0))⟫ := by
  rw [remainder_eq (by decide) h0]
  simp

variable [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] [CompleteSpace V] [IsProbabilityMeasure μ]

example {M : ℝ} (hK : BoundedForce K M) (hs : VelocityScore μ π S)
    (hF : Integrable (fun z => ‖S z‖ ^ 2) μ) :
    (∫ z, fluctuation μ π K S (z 0) (z 1) * fluctuation μ π K S (z 1) (z 0)
      ∂iid μ 2) = 0 :=
  orthogonal_terms hK hs hF (a := (0,1)) (b := (1,0)) (by decide)

-- No score integrability enters the diffusion cost at zero diffusivity.
example (u s : ℝ) : 0 * ‖u‖ ^ 2 + crossDiff 0 0 u s = 0 := by
  rw [diffusion_equal_identity, zero_mul]

example (u s : ℝ) :
    -(‖u‖ ^ 2 + crossDiff 1 0 u s) ≤ ‖s‖ ^ 2 / 4 := by
  have h := (diffusion_vanishing (V := ℝ) zero_le_one u s).2
  linarith

example {σ : ℝ} : mismatch σ σ = 0 := by
  simp [mismatch]

-- The solution constructed in Proposition 1 supplies the data used in
-- Theorem 2, including for deterministic dynamics and a single particle.
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {dx dv : Measure E} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] [NoAtoms dx]
  {d : ℕ} {k : E → E} {p : (Fin 1 → Phase E) → ℝ}

example (e : OrthonormalBasis (Fin d) ℝ E) (hk : MemLp k ⊤ dx)
    (hp : Density (iid (dx.prod dv) 1) p)
    (hf : Integrable (fun y => p y * Real.log (p y)) (iid (dx.prod dv) 1))
    (hi : Integrable (particleMoment (1/4)) (lawOfDensity (iid (dx.prod dv) 1) p)) :
    ∃ q U, q 0 = p ∧ ∀ T, 0 ≤ T → LiouvilleData (dx.prod dv) (convolutionForce k) e q U 0 T := by
  obtain ⟨q,U,h⟩ := proposition1_ae e hk (by decide) le_rfl (by norm_num) hp hf hi
  exact ⟨q,U,h.initial,h.data⟩

end

-- Proposition 2 supplies exactly the reference used for weak-strong uniqueness.
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {dx dv : Measure E} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] [NoAtoms dx]
  {d : ℕ} {k : E → E} {p : Phase E → ℝ} {X G : Phase E → E} {δ τ : ℝ}

example (e : OrthonormalBasis (Fin d) ℝ E) (hk : MemLp k ⊤ dx) (hτ : 0 ≤ τ)
    (h : SobolevDatum (dx.prod dv) (dx.prod dv) p X G δ) :
    ∃ T > 0, ∃ q : ℝ → Phase E → ℝ, q 0 =ᵐ[dx.prod dv] p ∧
      ∀ u U, VlasovData (dx.prod dv) (convolutionForce k) e u U τ T →
        u 0 =ᵐ[dx.prod dv] p → ∀ t ∈ Set.Icc 0 T, u t =ᵐ[dx.prod dv] q t := by
  obtain ⟨T,hT,q,Y,S,hq,hr⟩ := proposition2_ae e hk hτ h
  exact ⟨T,hT,q,hr.initial,fun _ _ hu h0 =>
    uniqueness_ae hk hq hu (h0.trans hr.initial.symm)⟩

-- In the periodic statement only the covering-space initial trace needs
-- to be restricted to one cell to obtain the same uniqueness conclusion.
example {C : TorusCell E} (e : OrthonormalBasis (Fin d) ℝ E) (hk : C.Kernel dx k)
    (hτ : 0 ≤ τ) (hp : ∀ a ∈ C.lattice, Function.Periodic p (a,0))
    (h : SobolevDatum (C.phase dx dv) (dx.prod dv) p X G δ) :
    ∃ T > 0, ∃ q : ℝ → Phase E → ℝ, q 0 =ᵐ[C.phase dx dv] p ∧
      ∀ u U, C.VlasovData dx dv (convolutionForce k) e u U τ T →
        u 0 =ᵐ[C.phase dx dv] p → ∀ t ∈ Set.Icc 0 T, u t =ᵐ[C.phase dx dv] q t := by
  obtain ⟨T,hT,q,Y,S,hq,hr⟩ := TorusCell.proposition2_ae e hk hτ hp h
  have hi : q 0 =ᵐ[C.phase dx dv] p := (C.phase_ac dx dv).ae_le hr.initial
  exact ⟨T,hT,q,hi,fun _ _ hu h0 =>
    TorusCell.uniqueness_ae hk hq hu (h0.trans hi.symm)⟩

end

-- The radial example supplies both the initial Sobolev hypotheses
-- and the second moment. No solutions are assumed as inputs.
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {dx : Measure E} [dx.IsAddHaarMeasure] [NoAtoms dx]
  {d : ℕ} {k : E → E}

open Filter
open scoped Topology

example (e : OrthonormalBasis (Fin d) ℝ E) (hk : MemLp k ⊤ dx)
    (dv : Measure E) [dv.IsAddHaarMeasure] :
    ∃ T > 0, ∃ q P U R,
      IndependentLimit (dx.prod dv) (convolutionForce k) e (Examples.model (dx.prod dv))
        q P U 0 1 T R ∧
      ∀ j : ℕ, 0 < j →
        Tendsto (fun n => uniformMarginal (dx.prod dv) j (P n) q T) atTop (𝓝 0) := by
  obtain ⟨T,hT,q,Y,S,P,U,_,_,h⟩ := independent_chaos_ae e hk
    (Examples.model_datum (dx.prod dv) zero_lt_one) zero_lt_one
    (Examples.model_moment (dx.prod dv)) le_rfl
  exact ⟨T,hT,q,P,U,_,h,h.fixed⟩

-- The explicit particle trajectories and radial density also give the
-- almost sure limit. No flow or reference solution needs to be assumed.
example (e : OrthonormalBasis (Fin d) ℝ E) (a : E) (dv : Measure E) [dv.IsAddHaarMeasure]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x : ∀ n, Ω → Fin n → Phase E)
    (hx : ∀ᶠ n in atTop, MeasurePreserving (x n) μ
      (iid (lawOfDensity (dx.prod dv) (Examples.model (dx.prod dv))) n)) :
    ∃ T > 0, ∃ q : ℝ → Phase E → ℝ, ∃ hp : DensityPath (dx.prod dv) q T,
      q 0 =ᵐ[dx.prod dv] Examples.model (dx.prod dv) ∧
      (∃ Y S θ, VlasovReference (dx.prod dv) (convolutionForce (fun _ => a)) e q Y S 0 T
        (1/2) θ) ∧
      ∀ᵐ ω ∂μ, VolumeFlow.convergesAtAllTimes (Examples.constantFlow dx dv a) hp
        (fun n => x n ω) := by
  have hk : MemLp (fun _ => a) ⊤ dx :=
    memLp_top_of_bound aestronglyMeasurable_const ‖a‖ (ae_of_all _ fun _ => le_rfl)
  obtain ⟨T,hT,q,Y,S,hq,hr,hl⟩ := deterministic_limit_ae e hk
    (Examples.model_datum (dx.prod dv) zero_lt_one) hx
  exact ⟨T,hT,q,hq.path,hr.initial,⟨Y,S,_,hq⟩,
    hl _ (Eventually.of_forall fun n => Examples.constantFlow_solves dx dv a n T)⟩

end

end JabinWang.Checks.JFA
