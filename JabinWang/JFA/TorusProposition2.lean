import JabinWang.JFA.TorusField

/-!
# Proposition 2 on the spatial torus

Both the initial distributional derivatives and the solution equation
are on the cover. All probability integrals use a single cell.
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

open Split

variable {k : V → V} {f p : Phase V → ℝ} {X₀ G₀ : Phase V → V} {τ L A : ℝ}

theorem reference_of_path
    (h : EnergyPath (C.phase dx dv) (periodic C dx).reducePhase f q τ T L A δ θ)
    (hτ : 0 ≤ τ) (hl : ∀ a ∈ C.lattice, Function.Periodic k a)
    (hb : BoundedForce (convolutionForce k) M)
    (he : KineticPDE (single V) (C.phase dx dv) e q
      (singleScore (meanDrift (C.phase dx dv) Prod.fst (convolutionForce k) q)) τ T C.faces) :
    C.VlasovReference dx dv (convolutionForce k) e q (positionGradient q)
      (velocityScore q) τ T δ θ := by
  have hp (t) : ∀ a ∈ C.lattice, Function.Periodic (q t) (a,0) := by
    intro a ha z
    refine ((h.regular t).invariant (z + (a,0))).symm.trans
      (Eq.trans ?_ ((h.regular t).invariant z))
    simp [Translations.reducePhase,periodic,C.reduce_add ha]
  have hd (t) := (stable_cell C dx).mp ((stable_cell C dx).mpr (hp t)).fderiv
  have hq : C.Periodic (Function.uncurry q) := by
    rintro a ha ⟨t,z⟩
    simp only [Prod.mk_add_mk,add_zero,Function.uncurry_apply_pair,hp t a ha z]
  obtain ⟨B,hB,hu⟩ := h.uniform
  refine ⟨⟨h.positive,h.path,h.position_measurable,h.score_measurable,hq,?_,?_,h.mass,
    ⟨B,hB,ae_of_all _ hu⟩,ae_of_all _ h.dx_weak,ae_of_all _ h.dv_weak⟩,hτ,h.exponential,?_⟩
  · rintro a ha ⟨t,z⟩
    simp only [Prod.mk_add_mk,add_zero,positionGradient,hd t a ha z]
  · rintro a ha ⟨t,z⟩
    simp only [Prod.mk_add_mk,add_zero,Function.uncurry_apply_pair,velocityScore,
      velocityPartial,hp t a ha z,hd t a ha z]
  · exact lift_equation hq h.joint (fun t => (h.regular t).nonneg) (mean_periodic hl q)
      (hb.mean_measurable h.path.measurable)
      (fun t => (hb.meanDrift_bound measurable_fst (q := q) (s := t)
        (h.regular t).toDensity).1) he

variable [NoAtoms dx] (e : OrthonormalBasis (Fin d) ℝ V)

/-- Local existence with the score estimate (1.8) on a periodic cell. -/
theorem proposition2_ae (hk : C.Kernel dx k) (hτ : 0 ≤ τ)
    (hp : ∀ a ∈ C.lattice, Function.Periodic p (a,0))
    (h : SobolevDatum (C.phase dx dv) (dx.prod dv) p X₀ G₀ δ) :
    let θ := initialIntegral (C.phase dx dv) p X₀ G₀ δ
    ∃ T > 0, ∃ q Y S,
      C.VlasovReference dx dv (convolutionForce k) e q Y S τ T (δ/2) θ ∧
      ReferenceEstimates (C.phase dx dv) (dx.prod dv) p X₀ G₀ q Y S τ T (δ/2) θ := by
  obtain ⟨l,he,hl,hb⟩ := hk.version
  obtain ⟨T,q,f,L,A,hq,hr,hw⟩ := h.construct ((stable_cell C dx).mpr hp)
    (C.phase_eq dx dv) C.strip_open.measurableSet hb (compatible_cell C dx hl)
    (cellPower C dx) hτ (C.inside dx dv) (determines_cell C dx dv) (cell_vlasov C dx dv e τ hb)
  exact ⟨T,hq.positive,q,_,_,(reference_of_path hq hτ hl hb hw).change_force he,hr⟩


end
end JabinWang.JFA.TorusCell
