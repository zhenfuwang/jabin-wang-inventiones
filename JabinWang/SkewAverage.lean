import JabinWang.SkewWeakHeat

/-!
# Commutation with time averaging and the weak reference equation
-/

namespace JabinWang

open MeasureTheory Filter Set Inviscid
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

namespace Potential

variable (A : Potential d)

theorem average_flux (hr : RegularDensity p g c B C) (hh : 0 < h) (σ s : ℝ)
    (j : Fin d) (x : Cell d) :
    A.flux σ (averageGradient h g) s j x =
      timeAverage h (fun z => A.flux σ g z.1 j z.2) (s,x) := by
  let μ := volume.restrict (Ioc (0 : ℝ) h)
  have hi (k : Fin d) : Integrable (fun r => g (s+r) k x) μ :=
    (integrable_const C).mono' ((hr.measurable k).comp
      ((measurable_const.add measurable_id).prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun r => hr.grad_bound k (s+r,x))
  have hj (k : Fin d) (_ : k ∈ Finset.univ) := (hi k).const_mul (A.coeff j k x)
  simp only [flux,act,averageGradient,timeAverage,intervalIntegral.integral_of_le hh.le]
  rw [integral_add ((hi j).const_mul σ) (integrable_finset_sum _ hj),integral_finset_sum _ hj]
  simp only [integral_const_mul,Finset.mul_sum,mul_add,mul_left_comm h⁻¹,μ]

theorem local_flux (hr : RegularDensity p g c B C) (σ : ℝ) (j : Fin d) :
    LocallyIntegrable (fun z => A.flux σ g z.1 j z.2) (cellTimeVolume d) :=
  bounded_local (A.flux_measurable hr.measurable σ j)
    (fun z => A.act_bound (hr.slices z.1).bound σ j z.2)

/-- The flux in the balance includes the factor σ already. -/
def Balance (p b : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) (σ T : ℝ) :=
  HeatBalance p b (A.flux σ g) 1 T

omit [InnerProductSpace ℝ E] in
theorem slice (hbal : A.Balance p b g σ T) (hr : RegularDensity p g c B C)
    (hb : SourceControl F b R) (hh : 0 < h) (hs : 0 ≤ s) (hu : s+h ≤ T) :
    CellDivergence (A.flux σ (averageGradient h g) s)
      (fun x => timeQuotient h p (s,x) - timeAverage h b (s,x)) := by
  have ht := (hr.average hh).slices s
  have ha : Integrable (fun x => timeQuotient h p (s,x)) (torusVolume d) :=
    (integrable_const _).mono'
      ((quotient_continuous hr.continuous h).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x => timeQuotient_bound hr.bounded h (s,x))
  have hi := average_integrable hb.locally_integrable hh s
  have hm := A.act_measurable ht.measurable σ
  refine ⟨hm,((quotient_continuous hr.continuous h).measurable.sub
    (timeAverage_measurable hb.measurable h)).comp (measurable_const.prodMk measurable_id),
    fun j => memLp_top_of_bound (hm j).aestronglyMeasurable (A.limitBound σ C)
      (ae_of_all _ (A.act_bound ht.bound σ j)),ha.sub hi,?_⟩
  intro ψ hψ
  simp only [sub_mul,integral_sub (hψ.integrable_mul_right ha) (hψ.integrable_mul_right hi),
    quotient_pair hr.continuous hψ,average_pair hb.locally_integrable hψ hh,
    hbal ψ hψ s (s+h) hs (le_add_of_nonneg_right hh.le) hu,one_mul,
    A.average_flux hr hh,average_pair (A.local_flux hr σ _) (hψ.partial _) hh,← Finset.mul_sum]
  ring

omit [InnerProductSpace ℝ E] in
theorem average (hbal : A.Balance p b g σ T) (hr : RegularDensity p g c B C)
    (hb : SourceControl F b R) (hh : 0 < h) (hs : t+h ≤ T) :
    DivergencePath (A.flux σ (averageGradient h g)) (fun z =>
      timeQuotient h p z - timeAverage h b z) (A.limitBound σ C) t := by
  have ht := hr.averaged_test hh
  refine ⟨A.flux_measurable ht.measurable σ,fun s _ => A.act_bound (fun j => ht.bound j s) σ,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hst
  exact A.slice hbal hr hb hh hst.1 ((add_le_add_right hst.2 h).trans hs)

end Potential

end Skew

end

end JabinWang
