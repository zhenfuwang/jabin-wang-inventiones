import JabinWang.TraceEstimate

/-!
# Compactness at the terminal time

A bound on the relative entropy with a bounded log reference implies
uniform absolute continuity of the joint laws. Along any ultrafilter of
good times their bounded observables converge simultaneously to a
probability density. A choice realizing the lower limit of entropy is
useful when the terminal trace is unspecified.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- A refinement on which a bounded real function approaches its lower limit. -/
theorem exists_ultrafilter_liminf {α : Type*} {l : Filter α} [l.NeBot] {g : α → ℝ}
    (hlo : l.IsBoundedUnder (· ≥ ·) g) (hhi : l.IsBoundedUnder (· ≤ ·) g) :
    ∃ U : Ultrafilter α, ↑U ≤ l ∧ Tendsto g (U : Filter α) (𝓝 (liminf g l)) := by
  let L := l ⊓ comap g (𝓝 (liminf g l))
  haveI : L.NeBot := by
    refine inf_neBot_iff.mpr ?_
    intro S hS T hT
    obtain ⟨V, hV, hVT⟩ := hT
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
    have hf := frequently_lt_of_liminf_lt hhi.isCobounded_ge hab.2
    have he := eventually_lt_of_lt_liminf hab.1 hlo
    obtain ⟨x, hxb, hax, hx⟩ := (hf.and_eventually (he.and (show ∀ᶠ i in l, i ∈ S from hS))).exists
    exact ⟨x, hx, hVT (hsub ⟨hax, hxb⟩)⟩
  exact ⟨Ultrafilter.of L, (Ultrafilter.of_le L).trans inf_le_left,
    tendsto_iff_comap.mpr ((Ultrafilter.of_le L).trans inf_le_right)⟩

private theorem density_pairing_bound {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {p φ : Ω → ℝ} {C : ℝ} (hp : ∀ x, 0 ≤ p x) (hm : ∫ x, p x ∂m = 1)
    (hb : ∀ x, ‖φ x‖ ≤ C) : ‖∫ x, p x * φ x ∂m‖ ≤ C := by
  have hi := integrable_of_integral_eq_one hm
  have ht : ∀ x, ‖p x * φ x‖ ≤ p x * C := by
    intro x
    rw [norm_mul, Real.norm_of_nonneg (hp x)]
    exact mul_le_mul_of_nonneg_left (hb x) (hp x)
  exact (norm_integral_le_of_norm_le (hi.mul_const C) (ae_of_all _ ht)).trans_eq
    (by rw [integral_mul_const, hm, one_mul])

/-- Tight control of probabilities of small sets supplies countable
additivity of the limit, even though the ultrafilter need not be countable. -/
theorem density_limit_ultrafilter {Ω ι : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    [IsProbabilityMeasure m] {p : ι → Ω → ℝ} {U : Ultrafilter ι} {C : ℝ}
    (hpos : ∀ i x, 0 ≤ p i x) (hm : ∀ i, Measurable (p i))
    (hmass : ∀ᶠ i in (U : Filter ι), (∫ x, p i x ∂m) = 1)
    (he : ∀ᶠ i in (U : Filter ι), Integrable (fun x => p i x * Real.log (p i x)) m ∧
      (∫ x, p i x * Real.log (p i x) ∂m) ≤ C) :
    ∃ q : Ω → ℝ, Measurable q ∧ (∀ x, 0 ≤ q x) ∧ (∫ x, q x ∂m) = 1 ∧
      ∀ φ : Ω → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
        Tendsto (fun i => ∫ x, p i x * φ x ∂m) (U : Filter ι) (𝓝 (∫ x, q x * φ x ∂m)) := by
  refine exists_setwise_density hpos hm hmass ?_ (entropy_uniform_ac hpos hmass he)
  rintro φ _ ⟨M, hM⟩
  let g := fun i => ∫ x, p i x * φ x ∂m
  have hb : ∀ᶠ i in (U : Filter ι), g i ∈ Icc (-M) M := by
    filter_upwards [hmass] with i hi
    rw [mem_Icc, ← abs_le, ← Real.norm_eq_abs]
    exact density_pairing_bound (hpos i) hi (fun x => by simpa using hM x)
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map g) hb
  exact ⟨a, ha⟩

variable {N d : ℕ} {p : (Fin N → Cell d) → ℝ} {v : ℝ → Cell d → ℝ}
  {t c s b C : ℝ}

/-- Removing the reference changes total entropy by at most N times
the uniform log bound. This also proves integrability of the absolute
entropy density at a previously exceptional time. -/
theorem EntropyAt.total (h : EntropyAt p (v s) b) (hN : 0 < N)
    (hv : TraceReference v t c) (hs : s ∈ Icc 0 t)
    (hp : ∀ x, 0 ≤ p x) (hm : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hC : ∀ x, ‖Real.log (v s x)‖ ≤ C) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    Integrable (fun x => p x * Real.log (p x)) m ∧
      (∫ x, p x * Real.log (p x) ∂m) ≤ b * N + N * C := by
  intro m
  let L := fun x => Real.log (productDensity N (v s) x)
  have hL (x) : ‖L x‖ ≤ N * C := by
    rw [show L x = _ from log_productDensity (fun i => hv.pos hs (x i))]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hC (x i)).trans_eq (by simp))
  have hi : MemLp L ∞ m := memLp_top_of_bound
    (measurable_productDensity N (hv.measurable hs)).log.aestronglyMeasurable
    (N * C) (ae_of_all _ hL)
  have htest : Integrable (fun x => p x * L x) m :=
    (integrable_of_integral_eq_one hm).mul_of_top_left hi
  have he : (fun x => p x * Real.log (p x)) =
      fun x => p x * Real.log (p x / productDensity N (v s) x) + p x * L x := by
    funext x
    rcases (hp x).eq_or_lt with hz | hpos
    · simp [← hz]
    · simp only [L, Real.log_div hpos.ne' (hv.prod_pos hs x).ne', mul_sub, sub_add_cancel]
  rw [he, integral_add h.integrable htest]
  exact ⟨h.integrable.add htest, add_le_add ((div_le_iff₀ (Nat.cast_pos.mpr hN)).mp h.bound)
    ((Real.le_norm_self _).trans (density_pairing_bound hp hm hL))⟩

end JabinWang
