import JabinWang.InviscidEntropy
import JabinWang.GradientSlab

/-!
# Fisher control for the viscous particle equation

A positive diffusivity gives a square-integrable score on almost every
initial interval. The construction uses the distributional particle
gradient. No gradient data are required at zero diffusivity.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {f D : Cell d → ℝ} {τ t s : ℝ}

def DiffusiveGradient (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (τ t : ℝ) : Prop :=
  0 < τ → DistributionGradient ρ w e t ∧
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i, AEStronglyMeasurable (w i)
      ((volume.restrict (Ioc 0 s)).prod (jointVolume N d))

theorem EnergyPath.score (h : EnergyPath ρ w f D τ t)
    (hg : DiffusiveGradient ρ w e τ t) (he : Orthonormal ℝ e) (hτ : 0 < τ)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    ∃ u : Fin N → ℝ × (Fin N → Cell d) → E,
      ∀ᵐ s ∂volume.restrict (Icc 0 t),
        let μ := particleLaw (jointVolume N d) ρ s
        (∀ i, MemLp (u i) 2 μ) ∧ CoordinateScore μ u e ∧
        scoreEnergy μ u = (totalFisher ρ w s).toReal := by
  obtain ⟨hd, hm⟩ := hg hτ
  obtain ⟨q, hv, hp, hn⟩ := h.toProbabilityData.version
  have hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData q w s := by
    filter_upwards [h.dissipation, hm, ae_restrict_mem measurableSet_Icc] with s hs hms hst
    exact (hs.fisher hτ h.toProbabilityData h0 hst.2 hms).congr_density (hv.on_prefix hst.2)
  have hj := (hd.congr hv).slices hv.measurable' hp (fun s _ => hn s) he hf
  have hh := fisherGradient_of_joint hv.measurable' hp (fun s _ => hn s) he hf hj
  refine ⟨densityScore q w, ?_⟩
  filter_upwards [hf, hh, ae_restrict_mem measurableSet_Icc] with s hfs hs hst
  obtain ⟨hL, hw⟩ := hs.score hv.measurable' hp
  dsimp only [jointVolume]
  rw [hv.law hst.2, hv.totalFisher hst.2]
  exact ⟨hL, hw, (scoreEnergy_densityScore hv.measurable' hp).trans
    (hfs.totalFisher_toReal hv.measurable' (ae_of_all _ fun z => hp z.1 z.2)).symm⟩

theorem tilted_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Fin N → Ω → E} (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (a : ℝ) :
    2 * a * scoreCross μ u v ≤ scoreEnergy μ u + a ^ 2 * scoreEnergy μ v := by
  let b (i : Fin N) (x : Ω) := a • v i x
  have hb (i) : MemLp (b i) 2 μ := (hv i).const_smul a
  have h₁ : scoreEnergy μ b = a ^ 2 * scoreEnergy μ v := by
    simp only [scoreEnergy, b, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      integral_const_mul, mul_sum]
  have h₂ : scoreCross μ u b = a * scoreCross μ u v := by
    simp only [scoreCross, b, real_inner_smul_right, integral_const_mul, mul_sum]
  have hh := scoreEnergy_nonneg μ (u - b)
  rw [scoreEnergy_sub hu hb, h₁, h₂] at hh
  linarith

end JabinWang.Inviscid
