import JabinWang.EssentialTrace
import JabinWang.JointMeasurable
import JabinWang.TorusSeparation

/-!
# A jointly measurable representative of the particle flow

The essential limit at each time determines a probability density. Continuity
of the probabilities of measurable sets permits a joint choice of versions.
Smooth joint tests identify that choice with the original law initially and
at almost every time in the interval.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology

variable {N d : ℕ}

/-- One density realizes the essential limits of all bounded observables
at every time, including both endpoints. -/
structure JointLimit (ρ q : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ) : Prop where
  measurable : Measurable (Function.uncurry q)
  nonneg : ∀ s x, 0 ≤ q s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, q s x ∂Measure.pi (fun _ => torusVolume d)) = 1
  limit : ∀ s ∈ Icc 0 t, ∀ φ : (Fin N → Cell d) → ℝ, Measurable φ →
    (∃ C, ∀ x, |φ x| ≤ C) →
      Tendsto (fun u => ∫ x, ρ u x * φ x ∂Measure.pi (fun _ => torusVolume d))
        (traceFilter t s) (𝓝 (∫ x, q s x * φ x ∂Measure.pi (fun _ => torusVolume d)))

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {t : ℝ}

/-- The representative is continuous when paired with any bounded measurable test. -/
theorem JointLimit.continuous (h : JointLimit ρ q t) (ht : 0 < t)
    {φ : (Fin N → Cell d) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ x, |φ x| ≤ C) :
    ContinuousOn (fun s => ∫ x, q s x * φ x ∂Measure.pi (fun _ => torusVolume d)) (Icc 0 t) :=
  continuousOn_of_traceFilter ht fun s hs => h.limit s hs φ hφ hb

theorem JointLimit.jointTraceContinuous (h : JointLimit ρ q t) (ht : 0 < t) :
    JointTraceContinuous q t :=
  fun _ hφ => h.continuous ht hφ.1.continuous.measurable hφ.2.2

/-- The distributional time balance and a uniform entropy bound select
a jointly measurable flow without changing the initial or almost-everywhere laws. -/
theorem JointWeakBalance.jointLimit (h : JointWeakBalance ρ t) (ht : 0 < t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (he : UniformParticleEntropy ρ t) :
    ∃ q, JointLimit ρ q t ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  choose! p hpm hpos hmass' hlim using h.density ht hm hp hmass he
  have hcont (S : Set (Fin N → Cell d)) (hS : MeasurableSet S) :
      ContinuousOn (fun s => ∫ x in S, p s x ∂m) (Icc 0 t) := by
    let φ := S.indicator (fun _ => (1 : ℝ))
    have hb (x) : |φ x| ≤ 1 := by by_cases hx : x ∈ S <;> simp [φ, hx]
    have heq (f : (Fin N → Cell d) → ℝ) : (∫ x, f x * φ x ∂m) = ∫ x in S, f x ∂m := by
      rw [← integral_indicator hS]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ S <;> simp [φ, hx]
    refine continuousOn_of_traceFilter (f := fun u => ∫ x, ρ u x * φ x ∂m) ht fun s hs => ?_
    rw [← heq]
    exact hlim s hs φ (measurable_const.indicator hS) ⟨1, hb⟩
  obtain ⟨q, hqm, hqp, hq⟩ := exists_jointly_measurable_density hpm hpos hmass' hcont
  have hq' : JointLimit ρ q t := by
    refine ⟨hqm, hqp, fun s hs => (integral_congr_ae (hq s hs)).trans (hmass' s hs), ?_⟩
    intro s hs φ hφ hb
    have heq : (∫ x, q s x * φ x ∂m) = ∫ x, p s x * φ x ∂m :=
      integral_congr_ae ((hq s hs).mul (ae_eq_refl φ))
    rw [heq]
    exact hlim s hs φ hφ hb
  have htest (φ) (hφ : JointPeriodicTest φ) :
      (∫ x, q 0 x * φ x ∂m) = (∫ x, ρ 0 x * φ x ∂m) ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 t), (∫ x, q s x * φ x ∂m) = ∫ x, ρ s x * φ x ∂m := by
    obtain ⟨f, hf₀, hfae, hf⟩ := h.limits ht.le hφ
    have heq (s) (hs : s ∈ Icc 0 t) : (∫ x, q s x * φ x ∂m) = f s := by
      haveI := traceFilter_neBot ht hs
      exact tendsto_nhds_unique (hq'.limit s hs φ hφ.1.continuous.measurable hφ.2.2) (hf s hs)
    refine ⟨(heq 0 (left_mem_Icc.mpr ht.le)).trans hf₀, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hfae] with s hs hs'
    exact (heq s hs).trans hs'
  have h₀ := left_mem_Icc.mpr ht.le
  refine ⟨q, hq', eq_of_joint_tests ⟨hqm.of_uncurry_left, hqp 0, hq'.mass 0 h₀⟩
    ⟨hm.of_uncurry_left, hp 0, hmass 0 h₀⟩ (fun φ hφ => (htest φ hφ).1), ?_⟩
  exact ae_eq_of_joint_tests (fun s hs => ⟨hqm.of_uncurry_left, hqp s, hq'.mass s hs⟩)
    (fun s hs => ⟨hm.of_uncurry_left, hp s, hmass s hs⟩) (fun φ hφ => (htest φ hφ).2)

end JabinWang
