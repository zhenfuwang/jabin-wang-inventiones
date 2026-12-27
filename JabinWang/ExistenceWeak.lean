import JabinWang.SetwiseDensity
import Mathlib.Topology.Compactness.Compact

/-!
# Weak convergence against essentially bounded coefficients

The limiting density must retain all linear terms of the particle
equation, including products with the measurable potentials in the
negative Sobolev decomposition.
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {l : Filter ι} {p : ι → Ω → ℝ} {q : Ω → ℝ}

def Weak (μ : Measure Ω) (l : Filter ι) (p : ι → Ω → ℝ) (q : Ω → ℝ) : Prop :=
  ∀ g : Ω → ℝ, MemLp g ∞ μ →
    Tendsto (fun i => ∫ x, p i x * g x ∂μ) l (𝓝 (∫ x, q x * g x ∂μ))

def SmallSets (μ : Measure Ω) (l : Filter ι) (p : ι → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set Ω, MeasurableSet S →
    μ.real S < δ → ∀ᶠ i in l, (∫ x in S, p i x ∂μ) ≤ ε

theorem bounded_version {g : Ω → ℝ} (hg : MemLp g ∞ μ) :
    ∃ f : Ω → ℝ, g =ᵐ[μ] f ∧ Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C := by
  let u := hg.1.mk g
  let C := (eLpNorm g ∞ μ).toReal
  let S := {x | |u x| ≤ C}
  have hm : Measurable u := hg.1.stronglyMeasurable_mk.measurable
  have hs : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp hm) measurable_const
  refine ⟨S.indicator u, ?_, hm.indicator hs, C, ?_⟩
  · have hb : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ eLpNorm g ∞ μ := by
      rw [eLpNorm_exponent_top]
      exact ae_le_eLpNormEssSup
    filter_upwards [hb, hg.1.ae_eq_mk] with x hx he
    have hu : x ∈ S := by
      change |u x| ≤ C
      rw [show u x = g x from he.symm]
      simpa only [C, toReal_enorm', Real.norm_eq_abs] using ENNReal.toReal_mono hg.2.ne hx
    rw [indicator_of_mem hu]
    exact he
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact hx
  rw [indicator_of_notMem hx, abs_zero]
  exact ENNReal.toReal_nonneg

theorem weak_of_bounded
    (h : ∀ φ : Ω → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      Tendsto (fun i => ∫ x, p i x * φ x ∂μ) l (𝓝 (∫ x, q x * φ x ∂μ))) :
    Weak μ l p q := by
  intro g hg
  obtain ⟨φ, he, hm, hb⟩ := bounded_version hg
  erw [integral_congr_ae ((ae_eq_refl q).mul he)]
  exact (h φ hm hb).congr' (Eventually.of_forall fun i =>
    integral_congr_ae ((ae_eq_refl (p i)).mul he.symm))

theorem pairing_bound {g f : Ω → ℝ} {C : ℝ} (hp : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (hb : ∀ x, |g x| ≤ C) :
    |∫ x, f x * g x ∂μ| ≤ (∫ x, f x ∂μ) * C := by
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const C)
  exact ae_of_all _ fun x => by
    rw [norm_mul, Real.norm_of_nonneg (hp x), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb x) (hp x)

variable [IsFiniteMeasure μ] {U : Ultrafilter ι}

theorem weak_probability (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, Measurable (p i))
    (hone : ∀ᶠ i in (U : Filter ι), (∫ x, p i x ∂μ) = 1)
    (hs : SmallSets μ U p) :
    ∃ q : Ω → ℝ, Measurable q ∧ (∀ x, 0 ≤ q x) ∧ (∫ x, q x ∂μ) = 1 ∧ Weak μ U p q := by
  have hlim (φ : Ω → ℝ) (_ : Measurable φ) (hb : ∃ C, ∀ x, |φ x| ≤ C) :
      ∃ a : ℝ, Tendsto (fun i => ∫ x, p i x * φ x ∂μ) (U : Filter ι) (𝓝 a) := by
    obtain ⟨C, hC⟩ := hb
    let g := fun i => ∫ x, p i x * φ x ∂μ
    have hbound : ∀ᶠ i in (U : Filter ι), g i ∈ Icc (-C) C := by
      filter_upwards [hone] with i hi
      rw [mem_Icc, ← abs_le]
      simpa only [hi, one_mul] using pairing_bound (hp i) (integrable_of_integral_eq_one hi) hC
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map g) hbound
    exact ⟨a, ha⟩
  obtain ⟨q, hq, hq', hm', hl⟩ := exists_setwise_density hp hm hone hlim hs
  exact ⟨q, hq, hq', hm', weak_of_bounded hl⟩

end JabinWang.Existence
