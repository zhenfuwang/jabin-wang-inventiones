import JabinWang.JFA.ProfileTranslation
import JabinWang.JFA.KernelTransfer

/-!
# A Lipschitz mean field for bounded measurable interactions

The difference is transferred to the density. In particular there
is no continuity assumption on the interaction kernel.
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

variable {D : Translations dx} {l : V → V}

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem CompatibleKernel.field (hl : CompatibleKernel D l) (p : Phase V → ℝ) (x : V) :
    Function.Periodic (JabinWang.JFA.field (lawOfDensity (dx.prod dv) p) Prod.fst
      (convolutionForce l)) (D.wrap x - x) := by
  intro y
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [convolutionForce,add_sub_right_comm y,hl x _]

variable [SigmaFinite dx] [SigmaFinite dv]

theorem field_translate (hp : Density (dx.prod dv) p) (hs : Stable D p)
    (hK : BoundedForce (convolutionForce l) M) (hl : CompatibleKernel D l) (x a : V) :
    field (lawOfDensity (dx.prod dv) p) Prod.fst (convolutionForce l) (x+a) =
    field (lawOfDensity (dx.prod dv) (fun z => p (z+(a,0)))) Prod.fst (convolutionForce l) x := by
  rw [field_density hp,field_density (hs.translate_density hp a)]
  let F (z : Phase V) := p z • convolutionForce l (x+a) z.1
  have hi : Stable D F := by
    intro y z
    simp only [F,hs y z,convolutionForce,Prod.fst_add,sub_add_eq_sub_sub,sub_eq_add_neg
      ((x+a)-z.1) (D.wrap y-y),(hl y).neg _]
  have hf : Measurable F := hp.measurable.smul (hK.measurable.comp
    (measurable_const.prodMk measurable_fst))
  refine (hi.translate_integral hf a).symm.trans ?_
  simp only [F,convolutionForce,Prod.fst_add,add_sub_add_right_eq_sub]

variable [μ.IsAddHaarMeasure]

theorem field_lipschitz (hm : dx.prod dv ≪ μ) (hp : Regular (dx.prod dv) D.reducePhase L A p)
    (hs : Stable D p) (he : EnergyBound (dx.prod dv) p δ θ)
    (hK : BoundedForce (convolutionForce l) M) (hl : CompatibleKernel D l) (x y : V) :
    dist (field (lawOfDensity (dx.prod dv) p) Prod.fst (convolutionForce l) x)
      (field (lawOfDensity (dx.prod dv) p) Prod.fst (convolutionForce l) y) ≤
      θ / δ * M * dist x y := by
  obtain ⟨hi,hb⟩ := he.gradient hp.toDensity
  have h := field_translate hp.toDensity hs hK hl y (x-y)
  rw [add_sub_cancel] at h
  rw [h,dist_eq_norm,dist_eq_norm x,mul_right_comm]
  exact (field_dist (hs.translate_density hp.toDensity _) hp.toDensity hK y).trans
    (mul_le_mul_of_nonneg_right ((variation_translate hm hp hs hi _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) hK.nonneg)


end
end JabinWang.JFA.Split
