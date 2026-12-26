import JabinWang.Theorem1Interior

/-!
# Versions of a measurable particle density

The initial law is recorded separately. At positive times positivity
and normalization need only hold almost everywhere. A measurable choice
of nonnegative probability densities preserves the law at every good
time and all initial subintervals of the space-time law.
-/

namespace JabinWang
open MeasureTheory Set Filter

variable {N d : ℕ} {ρ q p : ℝ → (Fin N → Cell d) → ℝ} {t s : ℝ}

/-- Equality of two measurable density versions, including the initial law. -/
structure ParticleVersion (ρ q : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  measurable' : Measurable (Function.uncurry q)
  initial : ρ 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] q 0
  agree : ∀ᵐ s ∂volume.restrict (Icc 0 t), ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] q s

/-- A probability law at time zero and almost every time. -/
structure ProbabilityData (ρ : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  initial : (∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ ρ 0 x) ∧
    (∫ x, ρ 0 x ∂Measure.pi fun _ => torusVolume d) = 1
  probability : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    (∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ ρ s x) ∧
      (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1

/-- Replace a null set of values by the positive part. If the mass
condition fails on an exceptional time slice, use the uniform law. -/
theorem ProbabilityData.version (h : ProbabilityData ρ t) :
    ∃ q, ParticleVersion ρ q t ∧ (∀ s x, 0 ≤ q s x) ∧
      ∀ s, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1 := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let a := fun s x => max (ρ s x) 0
  let M := fun s => ∫ x, a s x ∂m
  let q := fun s x => if M s = 1 then a s x else 1
  have ha : Measurable (Function.uncurry a) := h.measurable.max measurable_const
  have hM : Measurable M := ha.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable (Function.uncurry q) :=
    Measurable.ite (measurableSet_eq_fun (hM.comp measurable_fst) measurable_const)
      ha measurable_const
  have he (s) (hs : (∀ᵐ x ∂m, 0 ≤ ρ s x) ∧ (∫ x, ρ s x ∂m) = 1) : ρ s =ᵐ[m] q s := by
    have heq : a s =ᵐ[m] ρ s := hs.1.mono fun _ hx => max_eq_left hx
    have hms : M s = 1 := (integral_congr_ae heq).trans hs.2
    simpa only [q, if_pos hms] using heq.symm
  refine ⟨q, ⟨h.measurable, hm, he 0 h.initial, h.probability.mono he⟩, ?_, ?_⟩
  · intro s x
    unfold q a
    split
    · exact le_max_right _ _
    · exact zero_le_one
  · intro s
    by_cases hs : M s = 1
    · simpa only [q, if_pos hs] using hs
    · simp [q, hs]

namespace ParticleVersion

theorem symm (h : ParticleVersion ρ q t) : ParticleVersion q ρ t :=
  ⟨h.measurable', h.measurable, h.initial.symm, h.agree.mono fun _ hs => hs.symm⟩

theorem trans (h : ParticleVersion ρ q t) (h' : ParticleVersion q p t) :
    ParticleVersion ρ p t :=
  ⟨h.measurable, h'.measurable', h.initial.trans h'.initial,
    (h.agree.and h'.agree).mono fun _ hs => hs.1.trans hs.2⟩

theorem on_prefix (h : ParticleVersion ρ q t) (hs : s ≤ t) :
    Function.uncurry ρ =ᵐ[(volume.restrict (Ioc 0 s)).prod
      (Measure.pi fun _ => torusVolume d)] Function.uncurry q := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h.measurable h.measurable')).mpr ?_
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
    (Icc_subset_Icc_right hs)) h.agree

theorem law (h : ParticleVersion ρ q t) (hs : s ≤ t) :
    particleLaw (Measure.pi fun _ => torusVolume d) ρ s =
      particleLaw (Measure.pi fun _ => torusVolume d) q s := by
  apply withDensity_congr_ae
  exact (h.on_prefix hs).mono fun _ hz => congrArg ENNReal.ofReal hz

theorem slice (h : ParticleVersion ρ q t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleSlice ρ s = particleSlice q s := by
  filter_upwards [h.agree] with s hs
  unfold particleSlice
  exact congrArg (Measure.map (Prod.mk s))
    (withDensity_congr_ae (hs.mono fun _ hx => congrArg ENNReal.ofReal hx))

theorem pairing (h : ParticleVersion ρ q t) (s : ℝ) (φ : (Fin N → Cell d) → ℝ) :
    (fun u => ∫ x, ρ u x * φ x ∂Measure.pi (fun _ => torusVolume d)) =ᶠ[traceFilter t s]
      fun u => ∫ x, q u x * φ x ∂Measure.pi (fun _ => torusVolume d) :=
  (h.agree.mono fun _ hs => integral_congr_ae (hs.mul (ae_eq_refl φ))).filter_mono inf_le_right

theorem entropy (h : ParticleVersion ρ q t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ a : Cell d → ℝ,
      particleEntropy (torusVolume d) (ρ s) a = particleEntropy (torusVolume d) (q s) a := by
  filter_upwards [h.agree] with s hs
  intro a
  refine congrArg (· / (N : ℝ)) (integral_congr_ae ?_)
  filter_upwards [hs] with x hx
  simp only [hx]

theorem upper (h : ParticleVersion ρ q t) (r : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (σ σN c : ℝ) :
    FirstOrder.upper ρ r κ f t σ σN c = FirstOrder.upper q r κ f t σ σN c := by
  have hi : particleEntropy (torusVolume d) (ρ 0) (r 0) =
      particleEntropy (torusVolume d) (q 0) (r 0) := by
    refine congrArg (· / (N : ℝ)) (integral_congr_ae ?_)
    filter_upwards [h.initial] with x hx
    simp only [hx]
  have he : normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ 0) =
      normalizedEntropy N (Measure.pi fun _ => torusVolume d) (q 0) := by
    refine congrArg (· / (N : ℝ)) (integral_congr_ae ?_)
    filter_upwards [h.initial] with x hx
    simp only [hx]
  unfold FirstOrder.upper FirstOrder.coefficient
  rw [hi, he]

end ParticleVersion

end JabinWang
