import JabinWang.JFA.TorusProfile
import JabinWang.JFA.ProductTraces

/-!
# Logarithmic tests for the periodic weak equations
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

abbrev VlasovData (C : TorusCell V) (dx dv : Measure V) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V)
    (p : ℝ → Phase V → ℝ) (U : ℝ → Phase V → V) (σ T : ℝ) :=
  WeakData (single V) (C.phase dx dv) e p
    (singleScore (meanDrift (C.phase dx dv) Prod.fst K p)) (singleScore U) σ T C.faces

abbrev LiouvilleData (C : TorusCell V) (dx dv : Measure V) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V) {N : ℕ} (p : ℝ → (Fin N → Phase V) → ℝ)
    (U : ℝ → (Fin N → Phase V) → Fin N → V) (τ T : ℝ) :=
  WeakData (particles N V) (iid (C.phase dx dv) N) e p
    (particleDrift Prod.fst K N) U τ T (C.jointFaces N)

section Single
variable {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
  (hK : BoundedForce K M) (h : C.VlasovData dx dv K e p U σ T)
include hK h

theorem VlasovData.weak (hT : 0 ≤ T) :
    KineticLaw (single V) (C.phase dx dv) p (singleScore (meanDrift (C.phase dx dv) Prod.fst K p))
      (singleScore U) σ T C.faces :=
  h.equation.law (frame_single V) h.path h.score hT hK.nonneg h.entropy.nonneg
    (fun _ => hK.mean_measurable h.path.measurable)
    (fun s hs z _ => (hK.meanDrift_bound (q := p) measurable_fst (h.path.density s hs)).1 z)
    h.entropy.fisher

theorem Strong.vlasovTests (hq : C.Strong dx dv K e q X S σ T δ θ) (hc : ContinuousTrace q T) :
    VlasovTests (C.phase dx dv) Prod.fst K p q U S σ T := by
  obtain ⟨B,Q,G,ha,hQ⟩ := hq.profile hK hc
  obtain ⟨R,hb⟩ := hq.upper hc
  refine ha.testsOn (projects_one _) hq.path.density hb
    (hK.mean_measurable hq.path.measurable) (h.weak hK hq.positive.le) h.entropy
    (fun i j => (hQ j).one i) hq.positive.le (h.entropy.nonneg.eq_or_lt.imp_left Eq.symm)
    (M := 2 * M) ?_
  intro s hs z i
  have h1 := (hK.meanDrift_bound (q := p) measurable_fst (h.path.density s hs)).1
  have h2 := (hK.meanDrift_bound (q := q) measurable_fst (hq.path.density s hs)).1
  exact (norm_sub_le _ _).trans ((add_le_add (h1 z) (h2 z)).trans_eq (two_mul M).symm)

end Single

section Particles
variable {N : ℕ} {τ : ℝ} {p : ℝ → (Fin N → Phase V) → ℝ}
  {U : ℝ → (Fin N → Phase V) → Fin N → V}
  (hK : BoundedForce K M) (h : C.LiouvilleData dx dv K e p U τ T)
include hK h

theorem LiouvilleData.weak (hT : 0 ≤ T) (hn : 0 < N) :
    KineticLaw (particles N V) (iid (C.phase dx dv) N) p (particleDrift Prod.fst K N)
      U τ T (C.jointFaces N) :=
  h.equation.law (frame_particles N V) h.path h.score hT hK.nonneg h.entropy.nonneg
    (fun i => (hK.particleDrift_measurable measurable_fst 0 i).comp measurable_snd)
    (fun s _ z i => hK.particleDrift_le Prod.fst hn s z i) h.entropy.fisher

theorem Strong.liouvilleTests (hq : C.Strong dx dv K e q X S σ T δ θ) (hc : ContinuousTrace q T)
    (hn : 0 < N) (hσ : σ = 0 ∨ 0 < τ) :
    LiouvilleTests (C.phase dx dv) Prod.fst K p q U S τ σ T := by
  obtain ⟨B,Q,G,ha,hQ⟩ := hq.profile hK hc
  obtain ⟨R,hb⟩ := hq.upper hc
  refine ha.testsOn (projects_particles _ N) hq.path.density hb
    (hK.mean_measurable hq.path.measurable) (h.weak hK hq.positive.le hn) h.entropy
    (fun i j => (hQ j).many i) hq.positive.le hσ (M := 2 * M) ?_
  intro s hs z i
  have h2 := (hK.meanDrift_bound (q := q) measurable_fst (hq.path.density s hs)).1
  exact (norm_sub_le _ _).trans ((add_le_add (hK.particleDrift_le Prod.fst hn s z i)
    (h2 (z i))).trans_eq (two_mul M).symm)

end Particles

end
end JabinWang.JFA.TorusCell
