import JabinWang.JFA.EnergyPath
import JabinWang.JFA.TorusTrace

/-!
# Sobolev initial data in Proposition 2

The phase volume μ is used for integrals of probabilities and scores.
The volume ν on the covering space is used for weak derivatives.
Only the endpoint essential bounds are needed in addition to the
exponential integral. The latter already controls the L¹ gradient.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
    {ν : Measure (Phase V)} {X G : Phase V → V}

/-- Sum of the two logarithmic gradient lengths, with value zero on vacuum. -/
def scoreSize (p : Phase V → ℝ) (X G : Phase V → V) (z : Phase V) :=
  (‖X z‖ + ‖G z‖) / p z

/-- Distributional initial data. The existence of a Lipschitz representative
is a conclusion of the construction. -/
structure SobolevDatum (μ ν : Measure (Phase V)) (p : Phase V → ℝ)
    (X G : Phase V → V) (δ : ℝ) : Prop where
  density : Density μ p
  bounded : MemLp p ∞ ν
  position : MemLp X ∞ ν
  velocity : MemLp G ∞ ν
  dx : ∀ v, WeakPartial ν p (fun z => ⟪X z,v⟫) (v,0)
  dv : ∀ v, WeakPartial ν p (fun z => ⟪G z,v⟫) (0,v)
  positive : 0 < δ
  exponential : Integrable (fun z => p z * Real.exp (δ * scoreSize p X G z)) μ

theorem essential_norm_bound {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {m : Measure Y} {f : Y → E} (h : MemLp f ∞ m) :
    ∃ B ≥ 0, ∀ᵐ x ∂m, ‖f x‖ ≤ B := by
  refine ⟨(eLpNorm f ∞ m).toReal,ENNReal.toReal_nonneg,?_⟩
  have he : ∀ᵐ x ∂m, ‖f x‖ₑ ≤ eLpNorm f ∞ m := by
    rw [eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  filter_upwards [he] with x hx
  simpa only [toReal_enorm'] using ENNReal.toReal_mono h.2.ne hx

namespace SobolevDatum
variable [ν.IsAddHaarMeasure] (h : SobolevDatum μ ν p X G δ)
include h

theorem lipschitz_version :
    ∃ L ≥ 0, ∃ f : Phase V → ℝ, f =ᵐ[ν] p ∧ ∀ x y, dist (f x) (f y) ≤ L * dist x y := by
  obtain ⟨B,hB,hx⟩ := essential_norm_bound h.position
  obtain ⟨C,hC,hv⟩ := essential_norm_bound h.velocity
  let L := 2 * max B C
  have hL : 0 ≤ L := by unfold L; positivity
  have hp := h.bounded.locallyIntegrable le_top
  have hh {r : ℝ} (hr : 0 < r) (x y : Phase V) :
      dist (smoothAt ν hr p x) (smoothAt ν hr p y) ≤ L * dist x y :=
    smoothAt_phase_lipschitz hp (hB.trans (le_max_left _ _))
      (hx.mono fun _ hz => hz.trans (le_max_left _ _))
      (hv.mono fun _ hz => hz.trans (le_max_right _ _)) h.dx h.dv hr x y
  let err (n : ℕ) := L * (2 * level n)
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (level_limit.const_mul 2).const_mul L
  obtain ⟨f,_,hl,ht⟩ := limit_of_comparison
    (p := fun n z (_ : ℝ) => smoothAt ν (level_pos n) p z)
    (T := 0) (L := L) he (fun _ _ => continuousOn_const) (fun m n x y _ _ =>
      (compare_scales hp hL hh (level_pos m) (level_pos n) x y).trans_eq (by unfold err; ring))
  have h0 := left_mem_Icc.mpr (le_refl (0 : ℝ))
  refine ⟨L,hL,f 0,?_,hl 0 h0⟩
  filter_upwards [smoothAt_lebesgue level_pos level_limit hp] with z hz
  exact tendsto_nhds_unique (ht 0 h0 z) (hz (fun _ => z)
    (fun n => by rw [dist_self]; exact mul_nonneg (by norm_num) (level_pos n).le))

theorem profile {D : Split.Translations dx} (hm : dx.prod dv ≪ ν) (hp : μ = dx.prod dv)
    (hs : Split.Stable D p) :
    ∃ L A f, Split.Profile D dv L A f ∧ f =ᵐ[ν] p := by
  obtain ⟨L,hL,f,he,hl⟩ := h.lipschitz_version
  obtain ⟨A,_,hb⟩ := essential_norm_bound h.bounded
  have hc := (LipschitzWith.of_dist_le_mul (K := ⟨L,hL⟩) hl).continuous
  have hn : f = fun z => max (f z) 0 := by
    apply Measure.eq_of_ae_eq (μ := ν) _ hc (hc.max continuous_const)
    filter_upwards [he] with z hz
    exact (max_eq_left (hz.symm ▸ h.density.nonneg z)).symm
  have hu : f = fun z => min (f z) A := by
    apply Measure.eq_of_ae_eq (μ := ν) _ hc (hc.min continuous_const)
    filter_upwards [he,hb] with z hz h'
    exact (min_eq_left (hz.le.trans ((le_abs_self _).trans h'))).symm
  have hy : Split.Stable D f := by
    intro x
    have h1 : (fun z => f (z+(D.wrap x-x,0))) = f := by
      apply Measure.eq_of_ae_eq (μ := ν) _ (hc.comp (continuous_id.add continuous_const)) hc
      filter_upwards [he,(measurePreserving_add_right ν (D.wrap x-x,0)).quasiMeasurePreserving.ae he]
        with z hz ht
      exact ht.trans ((hs x z).trans hz.symm)
    exact congrFun h1
  subst μ
  refine ⟨L,A,f,⟨⟨⟨hc.measurable,fun z => ?_,(integral_congr_ae (hm.ae_le he)).trans
    h.density.mass⟩,hL,hl,fun z => ?_,hy.reduce⟩,hy⟩,he⟩
  · exact (le_max_right _ _).trans_eq (congrFun hn z).symm
  · exact (congrFun hu z).le.trans (min_le_right _ _)

end SobolevDatum


end
end JabinWang.JFA
