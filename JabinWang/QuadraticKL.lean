import JabinWang.QuadraticTraces

/-!
# The quadratic estimate in extended relative entropy

Keep 1/N on both sides. The same choice of traces works for every
positive lower bound on the particle diffusion.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {κ : KernelDistribution d} {t s σ σN c θ G : ℝ}

theorem FirstOrder.quadraticGrowth_anti (hθ : 0 < θ) (hσN : θ ≤ σN) :
    quadraticGrowth κ σN c G ≤ quadraticGrowth κ θ c G := by
  have hK := kernelNorm_nonneg κ
  have hp := hθ.trans_le hσN
  dsimp only [quadraticGrowth, cost, interactionConstant]
  gcongr

/-- The estimate is uniform in the choice of a positive lower bound
θ on the particle diffusivity. The reference diffusivity is unrestricted. -/
def QuadraticEstimate (ρ q : ℝ → (Fin N → Cell d) → ℝ) (r v : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (t σ σN c : ℝ) : Prop :=
  let G := FirstOrder.size r t
  let L := d * (G / c)
  let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
  ∀ θ, 0 < θ → θ ≤ σN → ∀ s ∈ Icc 0 t,
    particleKL (torusVolume d) (q s) (v s) + 1 / N ≤
      ENNReal.ofReal (Real.exp (FirstOrder.quadraticGrowth κ θ c G * s)) *
        (H₀ + 1 / N + ENNReal.ofReal (viscosityRate σ σN L * s))

theorem quadraticEstimate_of_traces (hN : 0 < N) (ht : 0 ≤ t) (hv : ReferenceVersion r v t c)
    (hρ : ProbabilityData ρ t)
    (htr : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
      ClosedTraces ρ q v t (FirstOrder.quadraticUpper ρ r κ t σN σ σN c)) :
    QuadraticEstimate ρ q r v κ t σ σN c := by
  unfold QuadraticEstimate
  intro G L H₀ θ hθ hσN s hs
  by_cases hi : H₀ = ∞
  · rw [hi, top_add, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact le_top
  have hj := htr hi
  have he := hj.estimate s hs
  have hk := (hv.initial_kl ht hN hρ).2
  have h0 : 0 ≤ particleEntropy (torusVolume d) (ρ 0) (r 0) := ENNReal.toReal_nonneg.trans_eq hk
  have hb : 0 ≤ viscosityRate σ σN L := viscosityRate_nonneg _ _ (hθ.trans_le hσN)
  have hB := he.bound.trans (shiftedUpper_mono h0 hs.1 hb
    (FirstOrder.quadraticGrowth_anti hθ hσN) le_rfl)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp := ae_of_all (Measure.pi fun _ => torusVolume d) (hj.nonneg s)
  have hz := particleKL_formula hN hp (hj.mass s hs) (ae_of_all _ (hv.pos hs)) (hv.density s hs).2
  have hl : 0 ≤ particleEntropy (torusVolume d) (q s) (v s) := ENNReal.toReal_nonneg.trans_eq hz.2
  have ha := ENNReal.ofReal_le_ofReal (le_sub_iff_add_le.mp hB)
  rw [ENNReal.ofReal_add hl (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_add (by positivity) (mul_nonneg hb hs.1),
    ENNReal.ofReal_add h0 (by positivity), ← hz.2, ← hk, ENNReal.ofReal_toReal hi,
    ENNReal.ofReal_toReal (hz.1.mpr he.integrable), ENNReal.ofReal_div_of_pos hn,
    ENNReal.ofReal_one, ENNReal.ofReal_natCast] at ha
  exact ha

/-- Recover the same estimate for the input laws almost everywhere. -/
theorem QuadraticEstimate.inequality (h : QuadraticEstimate ρ q r v κ t σ σN c)
    (hv : ReferenceVersion r v t c) (hq : ParticleVersion ρ q t)
    (hθ : 0 < θ) (hσN : θ ≤ σN) :
    let G := FirstOrder.size r t
    let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleKL (torusVolume d) (ρ s) (r s) + 1 / N ≤
      ENNReal.ofReal (Real.exp (FirstOrder.quadraticGrowth κ θ c G * s)) *
        (H₀ + 1 / N + ENNReal.ofReal (viscosityRate σ σN (d * (G / c)) * s)) := by
  intro G H₀
  filter_upwards [hq.agree, hv.agree, ae_restrict_mem measurableSet_Icc] with s hp hr hs
  rw [particleKL_congr hp (show r s =ᵐ[torusVolume d] v s from ae_restrict_of_ae hr.symm)]
  exact h θ hθ hσN s hs

end JabinWang
