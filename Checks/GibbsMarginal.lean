import Checks.GibbsDensity
import Checks.CosinePotential
import Checks.StrictEntropy
import JabinWang.TorusWeight

/-!
# Uniform one-particle marginals of the Gibbs law

The law is unchanged by a common translation of all particles.
An independent uniform translation makes any fixed coordinate uniform.
Comparing these two identities proves the marginal statement on
measurable sets, without smoothness assumptions on the tests.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {W : Cell d → ℝ}

/-- Reduce the translated coordinate into the half-open fundamental cell. -/
theorem cell_translate (a : Cell d) :
    MeasurePreserving (fun x => fracCell (x + a)) (torusVolume d) (torusVolume d) := by
  have hm : Measurable (fun x => fracCell (x + a)) :=
    measurable_fracCell.comp (measurable_id.add_const a)
  refine ⟨hm, ?_⟩
  ext S hS
  let f := S.indicator (1 : Cell d → ℝ)
  have hf : Measurable f := measurable_const.indicator hS
  have hper (b : Fin d → ℤ) : Function.Periodic (f ∘ fracCell) (fun i => (b i : ℝ)) :=
    fun x => congrArg f (fracCell_periodic b x)
  rw [← measureReal_eq_measureReal_iff, ← integral_indicator_one hS, ← integral_indicator_one hS,
    integral_map_of_stronglyMeasurable hm hf.stronglyMeasurable]
  refine (integral_cell_shift hper a).trans ?_
  exact integral_congr_ae (fracCell_ae.mono fun _ hx => congrArg f hx)

noncomputable def gibbsLaw (W : Cell d → ℝ) (N : ℕ) : Measure (Fin N → Cell d) :=
  (Measure.pi fun _ => torusVolume d).withDensity fun x => ENNReal.ofReal (gibbsDensity W x)

noncomputable def commonShift (a : Cell d) (x : Fin N → Cell d) : Fin N → Cell d :=
  fun i => fracCell (x i + a)

namespace PairPotential

theorem translation (h : PairPotential W) (a : Cell d) (x : Fin N → Cell d) :
    gibbsDensity W (commonShift a x) = gibbsDensity W x := by
  let b := fun i j => ⌊(x i + a) j⌋
  have he : commonShift a x + (fun i j => (b i j : ℝ)) = fun i => x i + a := by
    ext i j
    simp only [Pi.add_apply, commonShift, fracCell, b, Int.fract, sub_add_cancel]
  have hp := (h.density N).test.2.1 b (commonShift a x)
  rw [he] at hp
  rw [← hp]
  simp [gibbsDensity, gibbsEnergy]

theorem preserving (h : PairPotential W) (N : ℕ) (a : Cell d) :
    MeasurePreserving (commonShift a) (gibbsLaw W N) (gibbsLaw W N) := by
  let m := Measure.pi fun _ : Fin N => torusVolume d
  let p := fun x : Fin N → Cell d => ENNReal.ofReal (gibbsDensity W x)
  have ht : MeasurePreserving (commonShift a) m m :=
    measurePreserving_pi (fun _ => torusVolume d) (fun _ => torusVolume d)
      (f := fun _ x => fracCell (x + a)) (fun _ => cell_translate a)
  have hp : Measurable p := (h.density N).test.1.continuous.measurable.ennreal_ofReal
  refine ⟨ht.measurable, ?_⟩
  ext S hS
  change (m.withDensity p).map (commonShift a) S = m.withDensity p S
  rw [Measure.map_apply ht.measurable hS, withDensity_apply p (ht.measurable hS),
    withDensity_apply p hS, ← lintegral_indicator (ht.measurable hS),
    ← lintegral_indicator hS, ← ht.lintegral_comp (hp.indicator hS)]
  refine lintegral_congr fun x => ?_
  by_cases hx : commonShift a x ∈ S <;> simp [hx, p, h.translation]

/-- Every particle has exactly the uniform reference law. -/
theorem marginal (h : PairPotential W) (i : Fin N) :
    MeasurePreserving (fun x => x i) (gibbsLaw W N) (torusVolume d) := by
  let m := torusVolume d
  let μ := gibbsLaw W N
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_of_mass
    (fun x => ((h.density N).positive x).le) (h.density N).mass
  have ht : Measurable (Function.uncurry (commonShift (N := N) (d := d))) :=
    measurable_pi_lambda _ fun l => measurable_fracCell.comp
      (((measurable_pi_apply l).comp measurable_snd).add measurable_fst)
  have ha : MeasurePreserving (fun z : Cell d × (Fin N → Cell d) => commonShift z.1 z.2)
      (m.prod μ) μ :=
    measurePreserving_snd.comp ((MeasurePreserving.id m).skew_product ht
      (ae_of_all _ fun a => (h.preserving N a).map_eq))
  have hb : MeasurePreserving (fun z : (Fin N → Cell d) × Cell d => fracCell (z.2 + z.1 i))
      (μ.prod m) m := by
    have hm : Measurable (Function.uncurry (fun x : Fin N → Cell d =>
        fun a => fracCell (a + x i))) :=
      measurable_fracCell.comp (measurable_snd.add ((measurable_pi_apply i).comp measurable_fst))
    exact measurePreserving_snd.comp ((MeasurePreserving.id μ).skew_product hm
      (ae_of_all _ fun x => (cell_translate (x i)).map_eq))
  refine ⟨measurable_pi_apply i, ?_⟩
  have hc := ha.comp (Measure.measurePreserving_swap (μ := μ) (ν := m))
  change μ.map (fun x => x i) = m
  rw [← hc.map_eq, Measure.map_map (measurable_pi_apply i) hc.measurable]
  change (μ.prod m).map (fun z => fracCell (z.1 i + z.2)) = m
  simpa only [add_comm] using hb.map_eq

end PairPotential

/-- The positive relative entropy comes from correlations. Every
one-particle law is uniform, yet their product differs from the joint law. -/
theorem cosine_correlated (hN : 1 < N) (j : Fin d) :
    let μ := gibbsLaw (cosinePotential j) N
    (∀ i : Fin N, MeasurePreserving (fun x => x i) μ (torusVolume d)) ∧
      μ ≠ Measure.pi (fun _ => torusVolume d) := by
  intro μ
  have h := cosine_pair j
  refine ⟨h.marginal, fun he => ?_⟩
  have hn : 0 < N := zero_lt_one.trans hN
  have hx := cosine_nonzero hN (⟨0, hn⟩ : Fin N) j
  apply ((h.density N).strict_kl hx).ne'
  unfold μ gibbsLaw at he
  simp [particleKL, densityKL, productDensity, he]

end JabinWang.Checks
