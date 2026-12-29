import JabinWang.JFA.UniformVariation
import JabinWang.JFA.KineticLimit
import JabinWang.JFA.WeakComparison

/-!
# Identification of the nonlinear mean force

Convergence in total variation controls the field uniformly in space,
including for a discontinuous bounded interaction.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem field_density (hp : Density μ p) (x : V) :
    field (lawOfDensity μ p) Prod.fst K x = ∫ z, p z • K x z.1 ∂μ := by
  rw [field,lawOfDensity,integral_withDensity_eq_integral_toReal_smul hp.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp.nonneg _)]

theorem field_finite (hp : Density μ p) (hK : BoundedForce K M) (x : V) :
    Integrable (fun z => p z • K x z.1) μ := by
  refine (hp.integrable.mul_const M).mono'
    (hp.measurable.smul (hK.measurable.comp
      (measurable_const.prodMk measurable_fst))).aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by
    rw [norm_smul,Real.norm_of_nonneg (hp.nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK.bound _ _) (hp.nonneg _)

theorem field_dist (hf : Density μ f) (hg : Density μ g) (hK : BoundedForce K M) (x : V) :
    ‖field (lawOfDensity μ f) Prod.fst K x - field (lawOfDensity μ g) Prod.fst K x‖ ≤
      variation μ f g * M := by
  rw [field_density hf,field_density hg,← integral_sub (field_finite hf hK x) (field_finite hg hK x),
    variation,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hf.integrable.sub hg.integrable).abs.mul_const M) ?_
  filter_upwards with y
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hK.bound _ _) (abs_nonneg _)

variable [SigmaFinite dx] [dv.IsAddHaarMeasure] {D : Translations dx}
    {hp : Density (dx.prod dv) p} {B : Boundary (Phase V)}
    (hK : BoundedForce K M)

theorem mean_limit (hT : 0 ≤ T)
    (u : StrongPath (dx.prod dv) (vlasov D dv e τ hK).rule hp W L A q T) :
    DriftLimit (vlasov D dv e τ hK) hp
      (singleScore (meanDrift (dx.prod dv) Prod.fst K q)) T := by
  let R := (vlasov D dv e τ hK).rule
  refine ⟨fun _ => hK.mean_measurable u.path.measurable,fun t ht y _ =>
    (hK.meanDrift_bound measurable_fst (q := q) (s := t) (u.path.density t ht)).1 y,?_⟩
  obtain ⟨a,ha,he⟩ := u.before.control hT (before_path R hp T) u.path
  refine ⟨fun n => a n * M,by simpa using ha.mul_const M,fun n t ht y _ => ?_⟩
  exact (field_dist ((before_path R hp T n).density t ht) (u.path.density t ht) hK y.1).trans
    (mul_le_mul_of_nonneg_right (he n t ht) hK.nonneg)

theorem mean_equation (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hs : Streaming (single V) B (vlasov D dv e τ hK).rule)
    (u : StrongPath (dx.prod dv) (vlasov D dv e τ hK).rule hp W L A q T) :
    KineticPDE (single V) (dx.prod dv) e q
      (singleScore (meanDrift (dx.prod dv) Prod.fst K q)) τ T B := by
  let R := (vlasov D dv e τ hK).rule
  exact (vlasov D dv e τ hK).equation hs hτ (mean_limit hK hT u) u.toLimitPath fun t ht =>
    ⟨u.before.cylinder (before_path R hp T) u.path ht,
      u.after.cylinder (after_path R hp T) u.path ht⟩


end
end JabinWang.JFA.Split
