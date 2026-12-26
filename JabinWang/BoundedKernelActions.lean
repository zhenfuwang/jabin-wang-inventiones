import JabinWang.SlabEquation

/-!
# Kernel actions from bounded potentials and the score

The empirical divergence is defined by duality with the gradient of the
density. For the mean divergence the same duality holds by the weak
gradient identity for the mean potential. The score energy supplies
integrability of the density gradient under the unweighted product law.
-/

namespace JabinWang
open MeasureTheory Set Filter Finset InteractionFields
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s t K : ℝ}

section Duality
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : ℝ → X → ℝ}
  {v w : Fin N → ℝ × X → E}

/-- Finite score energy controls the density gradient in L¹. -/
theorem integrable_density_gradient [IsFiniteMeasure (particleLaw ν f s)]
    (hm : Measurable (Function.uncurry f)) (hp : ∀ q x, 0 ≤ f q x)
    {u : ℝ × X → E} (hu : MemLp u 2 (particleLaw ν f s)) :
    Integrable (fun z : ℝ × X => f z.1 z.2 • u z) ((volume.restrict (Ioc 0 s)).prod ν) := by
  have hi := hu.integrable (by norm_num)
  have hw : Measurable (fun z : ℝ × X => ENNReal.ofReal (f z.1 z.2)) := hm.ennreal_ofReal
  have h := (integrable_withDensity_iff_integrable_smul' hw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi
  simpa only [ENNReal.toReal_ofReal (hp _ _)] using h

/-- The divergence action extends to the density by its L¹ gradient.
Once that extension is used as the definition of the pairing, the
gradient itself gives a constant approximating sequence. -/
theorem DensityDivergencePairing.of_score [IsFiniteMeasure (particleLaw ν f s)]
    (hm : Measurable (Function.uncurry f)) (hp : ∀ q x, 0 ≤ f q x)
    (hv : ∀ i, MemLp (v i) 2 (particleLaw ν f s))
    (hw : ∀ i, StronglyMeasurable (w i))
    (hb : ∀ i, ∀ᵐ z ∂(volume.restrict (Ioc 0 s)).prod ν, ‖w i z‖ ≤ K) :
    DensityDivergencePairing ν f s v w (-scoreCross (particleLaw ν f s) v w) := by
  let g := fun i (z : ℝ × X) => f z.1 z.2 • v i z
  have hg (i) : Integrable (g i) ((volume.restrict (Ioc 0 s)).prod ν) :=
    integrable_density_gradient hm hp (hv i)
  refine ⟨fun i => (hw i).aestronglyMeasurable, ⟨K, hb⟩, hg, fun _ => g,
    fun _ => -scoreCross (particleLaw ν f s) v w, fun _ => hg, ?_, ?_, tendsto_const_nhds⟩
  · intro i
    simp [g]
  · intro _
    unfold scoreCross
    refine congrArg Neg.neg (sum_congr rfl fun i _ => ?_)
    have hwf : Measurable (fun z : ℝ × X => ENNReal.ofReal (f z.1 z.2)) := hm.ennreal_ofReal
    rw [particleLaw, integral_withDensity_eq_integral_toReal_smul hwf
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [g, ENNReal.toReal_ofReal (hp _ _), smul_eq_mul, real_inner_smul_left]

end Duality

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}

private theorem measured_row {F : ℝ → Cell d → Cell d → ℝ}
    (hF : Measurable (fun z : ℝ × Cell d × Cell d => F z.1 z.2.1 z.2.2))
    (i : Fin N) : Measurable (fun z : ℝ × (Fin N → Cell d) => empiricalRowMean (F z.1) i z.2) := by
  unfold empiricalRowMean
  have hj (j : Fin N) (_ : j ∈ Finset.univ) :
      Measurable (fun z : ℝ × (Fin N → Cell d) => F z.1 (z.2 i) (z.2 j)) := by
    have h : Measurable (fun z : ℝ × (Fin N → Cell d) => (z.1, z.2 i, z.2 j)) := by fun_prop
    exact hF.comp h
  exact (Finset.measurable_sum _ hj).div_const _

private theorem measured_mean {F : ℝ → Cell d → Cell d → ℝ}
    (hr : Measurable (Function.uncurry r))
    (hF : Measurable (fun z : ℝ × Cell d × Cell d => F z.1 z.2.1 z.2.2))
    (i : Fin N) : Measurable (fun z : ℝ × (Fin N → Cell d) =>
      ∫ y, F z.1 (z.2 i) y ∂referenceLaw (torusVolume d) r z.1) := by
  let G := fun a : (ℝ × (Fin N → Cell d)) × Cell d =>
    (ENNReal.ofReal (r a.1.1 a.2)).toReal • F a.1.1 (a.1.2 i) a.2
  have ht : Measurable (fun a : (ℝ × (Fin N → Cell d)) × Cell d =>
      (a.1.1, a.1.2 i, a.2)) := by fun_prop
  have hm : Measurable G :=
    (hr.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal.ennreal_toReal.smul
      (hF.comp ht)
  have he (z : ℝ × (Fin N → Cell d)) :
      (∫ y, F z.1 (z.2 i) y ∂referenceLaw (torusVolume d) r z.1) =
      ∫ y, G (z, y) ∂torusVolume d :=
    integral_withDensity_eq_integral_toReal_smul hr.of_uncurry_left.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _
  simp_rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem coordinate_sum_measurable {F : Fin d → ℝ × (Fin N → Cell d) → ℝ}
    (hF : ∀ k, Measurable (F k)) (e : Fin d → E) :
    StronglyMeasurable (fun z => ∑ k, F k z • e k) := by
  let g := fun k z => F k z • e k
  have h (k) (_ : k ∈ Finset.univ) : StronglyMeasurable (g k) :=
    (hF k).stronglyMeasurable.smul stronglyMeasurable_const
  rw [show (fun z => ∑ k, F k z • e k) = ∑ k, g k by funext z; rw [sum_apply]]
  exact Finset.stronglyMeasurable_sum univ h

private theorem coordinate_sum_bound {a : Fin d → ℝ}
    (he : Orthonormal ℝ e) (ha : ∀ j, |a j| ≤ K) : ‖∑ j, a j • e j‖ ≤ d * K := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => ?_ : ∀ j ∈ Finset.univ,
    ‖a j • e j‖ ≤ K)).trans_eq ?_)
  · simpa [norm_smul, he.norm_eq_one] using ha j
  · simp

private theorem reference_probability (hs : s ∈ Icc 0 t)
    (hr : ∀ᵐ q ∂volume.restrict (Icc 0 t), (∀ᵐ x ∂volume, 0 ≤ r q x) ∧
      (∫ x, r q x ∂torusVolume d) = 1) :
    ∀ᵐ z ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ : Fin N => torusVolume d),
      IsProbabilityMeasure (referenceLaw (torusVolume d) r z.1) := by
  have hsub : Ioc 0 s ⊆ Icc 0 t := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
  have ha : ∀ᵐ q ∂volume.restrict (Ioc 0 s),
      IsProbabilityMeasure (referenceLaw (torusVolume d) r q) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hr] with q hq
    constructor
    rw [referenceLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hq.2)
        (ae_restrict_of_ae hq.1), hq.2, ENNReal.ofReal_one]
  exact Measure.quasiMeasurePreserving_fst.ae ha

/-- Measurability in time of both potential components, boundedness and
the energy of the score yield all particle-level kernel actions. The
empirical divergence is interpreted by score duality. Only the mean
divergence must agree with the given reference equation. -/
theorem kernelActions_of_fields
    (hs : s ∈ Icc 0 t) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hrm : Measurable (Function.uncurry r))
    (hr : ∀ᵐ q ∂volume.restrict (Icc 0 t), (∀ᵐ x ∂volume, 0 ≤ r q x) ∧
      (∫ x, r q x ∂torusVolume d) = 1)
    (hV : ∀ k, Measurable (fun z : ℝ × Cell d × Cell d => (P z.1).V k z.2.1 z.2.2))
    (hVb : ∀ q k x y, |(P q).V k x y| ≤ K)
    (hU : ∀ k, Measurable (fun z : ℝ × Cell d × Cell d => (P z.1).U k z.2.1 z.2.2))
    (hUb : ∀ q k x y, |(P q).U k x y| ≤ K)
    (hd : ∀ i, MemLp (R.lift i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hf : Integrable (liftSum N R.divF) (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hc : Integrable (liftSum N R.divMean) (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hmean : (∫ z, liftSum N R.divMean z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s) =
      -scoreCross (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u
        (meanPotential (torusVolume d) r P e)) :
    KernelActions (torusVolume d) ρ r u e P R s
      (-scoreCross (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u
        (empiricalPotential e P)) := by
  let ν := Measure.pi fun _ : Fin N => torusVolume d
  let m := (volume.restrict (Ioc 0 s)).prod ν
  let μ := particleLaw ν ρ s
  have hμ : μ ≪ m := withDensity_absolutelyContinuous _ _
  haveI : IsFiniteMeasure (particleLaw ν ρ s) :=
    particleLaw_finite hm hp (fun q hq => hmass q (Icc_subset_Icc_right hs.2 hq))
  have hprob := reference_probability (N := N) hs hr
  have hau (i : Fin N) : StronglyMeasurable (empiricalPotential e P i) :=
    coordinate_sum_measurable
      (fun k => measured_row (F := fun q => (P q).U k) (hU k) i) e
  have hmu (i : Fin N) : StronglyMeasurable (meanPotential (torusVolume d) r P e i) :=
    coordinate_sum_measurable
      (fun k => measured_mean (F := fun q => (P q).U k) hrm (hU k) i) e
  have hab (i : Fin N) : ∀ᵐ z ∂m, ‖empiricalPotential e P i z‖ ≤ d * K := by
    refine ae_of_all _ fun z => coordinate_sum_bound he ?_
    intro k
    rw [empiricalRowMean, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
      div_le_iff₀ (Nat.cast_pos.mpr i.pos : (0 : ℝ) < N)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hUb _ _ _ _).trans_eq ?_)
    simp [mul_comm]
  have hmb (i : Fin N) : ∀ᵐ z ∂m,
      ‖meanPotential (torusVolume d) r P e i z‖ ≤ d * K := by
    filter_upwards [hprob] with z hz
    haveI := hz
    refine coordinate_sum_bound he fun k => ?_
    have hb (y : Cell d) : ‖(P z.1).U k (z.2 i) y‖ ≤ K := by
      rw [Real.norm_eq_abs]
      exact hUb _ _ _ _
    simpa using norm_integral_le_of_norm_le_const
      (ae_of_all (referenceLaw (torusVolume d) r z.1) hb)
  have hmat (i : Fin N) (k : Fin (d * d)) :
      MemLp (matrixFluctuation (torusVolume d) r P i k) ∞ μ := by
    have hmV : Measurable (matrixFluctuation (torusVolume d) r P i k) := by
      unfold matrixFluctuation
      simp_rw [empiricalRowMean_centered]
      exact (measured_row (F := fun q => (P q).V k) (hV k) i).sub
        (measured_mean (F := fun q => (P q).V k) hrm (hV k) i)
    refine memLp_top_of_bound hmV.aestronglyMeasurable (2 * K) ?_
    filter_upwards [hμ.ae_le hprob] with z hz
    haveI := hz
    have hK := (abs_nonneg _).trans (hVb s k 0 0)
    have hVs (a) : Measurable (Function.uncurry ((P z.1).V a)) :=
      (hV a).comp measurable_prodMk_left
    rw [Real.norm_eq_abs]
    exact matrixFluctuation_bound hK hVs (hVb z.1) i k z.2
  refine ⟨fun i => MemLp.of_bound (hau i).aestronglyMeasurable _ (hμ.ae_le (hab i)),
    fun i => MemLp.of_bound (hmu i).aestronglyMeasurable _ (hμ.ae_le (hmb i)), hd,
    fun i k => (hmat i k).aestronglyMeasurable, hf, hc,
    DensityDivergencePairing.of_score hm hp hu hau hab, ?_⟩
  rw [hmean]
  exact DensityDivergencePairing.of_score hm hp hu hmu hmb

end JabinWang
