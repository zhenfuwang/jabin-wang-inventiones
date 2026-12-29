import JabinWang.JFA.InitialLimit
import JabinWang.JFA.Torus

/-!
# Propagation of chaos from the initial data alone

Propositions 1 and 2 furnish the two solutions needed in Theorem 2.
The same construction also gives the comparison solution for Theorem 1.
Both statements below include deterministic dynamics as well as unequal
particle and limiting diffusivities.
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

/-- The local mean field limit on Euclidean phase space. -/
theorem local_chaos_ae (hk : MemLp k ∞ dx)
    (hf : SobolevDatum (dx.prod dv) (dx.prod dv) f X G δ)
    (h : InitialFamily (dx.prod dv) f u τ σ r)
    (hz : σ = 0 → VanishingStart (dx.prod dv) f X G u τ) :
    let θ := initialIntegral (dx.prod dv) f X G δ
    ∃ T > 0, ∃ q Y S P U,
      VlasovReference (dx.prod dv) (convolutionForce k) e q Y S σ T (δ/2) θ ∧
      ReferenceEstimates (dx.prod dv) (dx.prod dv) f X G q Y S σ T (δ/2) θ ∧
      ParticleLimit (dx.prod dv) (convolutionForce k) e q u P U τ r T := by
  obtain ⟨T,hT,q,Y,S,hq,hr⟩ := proposition2_ae e hk h.limit_nonneg hf
  obtain ⟨P,U,hs⟩ := select_solutions (B := fun _ => .free _) fun n hn =>
    proposition1_ae e hk hn (h.nonneg n hn) h.order (h.density n hn) (h.entropy n hn)
      (h.moment n hn)
  have hw := weak_data_of_solutions hs hT.le
  refine ⟨T,hT,q,Y,S,P,U,hq,hr,h.converges (Measure.AbsolutelyContinuous.rfl)
    hf.density hq.path hr hz hs ?_ ?_⟩
  · exact theorem2_equal_ae hk hq hw
  · exact theorem2_ae hk hq hw h.diffusion

/-- The local mean field limit on a flat position torus. -/
theorem TorusCell.local_chaos_ae (hk : C.Kernel dx k)
    (hp : ∀ a ∈ C.lattice, Function.Periodic f (a,0))
    (hf : SobolevDatum (C.phase dx dv) (dx.prod dv) f X G δ)
    (h : InitialFamily (C.phase dx dv) f u τ σ r)
    (hz : σ = 0 → VanishingStart (C.phase dx dv) f X G u τ) :
    let θ := initialIntegral (C.phase dx dv) f X G δ
    ∃ T > 0, ∃ q Y S P U,
      C.VlasovReference dx dv (convolutionForce k) e q Y S σ T (δ/2) θ ∧
      ReferenceEstimates (C.phase dx dv) (dx.prod dv) f X G q Y S σ T (δ/2) θ ∧
      ParticleLimit (C.phase dx dv) (convolutionForce k) e q u P U τ r T C.jointFaces := by
  obtain ⟨T,hT,q,Y,S,hq,hr⟩ := TorusCell.proposition2_ae e hk h.limit_nonneg hp hf
  obtain ⟨P,U,hs⟩ := select_solutions (B := C.jointFaces) fun n hn =>
    TorusCell.proposition1_ae e hk hn (h.nonneg n hn) h.order (h.density n hn) (h.entropy n hn)
      (h.moment n hn)
  have hw := weak_data_of_solutions hs hT.le
  refine ⟨T,hT,q,Y,S,P,U,hq,hr,h.converges (C.phase_ac dx dv)
    hf.density hq.path hr hz hs ?_ ?_⟩
  · exact TorusCell.theorem2_equal_ae hk hq hw
  · exact fun h0 => TorusCell.theorem2_ae hk hq hw h0 h.diffusion


end
end JabinWang.JFA
