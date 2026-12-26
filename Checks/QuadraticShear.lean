import Checks.BelowDiffusion
import Checks.HeatTheorem

/-!
# The singular example with smaller particle diffusivity

The same particle system is tested against two references. With the
nonstationary heat profile, the entropy is positive and the error
depends on the viscosity. With the uniform reference the initial error
is zero and the family satisfies the inverse particle count estimate.
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {t : ℝ}

theorem belowDiffusion_solution (ht : 0 < t) (N : ℕ) (hn : 0 < N) :
    EntropySolution (N := N) (fun _ _ => 1) shearBasis (shearField singularProfile) 0
      lineKernel (belowDiffusion N) t := by
  have hp : 0 < belowDiffusion N := (by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (belowDiffusion_range hn).1
  exact ⟨0, (lineKernel_theorem1 hn ht hp).2.2.1.toCompactEntropySolution⟩

theorem quadratic_heat (ht : 0 < t) (N : ℕ) (hn : 0 < N) :
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := heatProfile 1
    let G := FirstOrder.size r t
    let A := FirstOrder.quadraticGrowth lineKernel (1 / 2) (1 / 2) G
    let L := (2 : ℝ) * (G / (1 / 2))
    let H := fun s => particleKL (torusVolume 2) (p s) (r s)
    ∀ s ∈ Icc 0 t, 0 < H s ∧ H s + 1 / N ≤ ENNReal.ofReal (Real.exp (A * s)) *
      (H 0 + 1 / N + ENNReal.ofReal (1 / 4 / N / (2 * belowDiffusion N) * L ^ 2 * s)) := by
  intro p r G A L H
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hF := (singularShear_current N).1
  have hr := heat_reference one_pos t
  have heq := hr.compactFlux ht hk hd shearBasis_orthonormal hF (heat_line_equation one_pos t)
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e hk hd hF (hr.regularity ht.le)
    (referenceExponent_mem 2) heq
  have hle := (belowDiffusion_range hn).1
  have hu := hv.of_continuous hn ht (hc.trans_le hle) (belowDiffusion_solution ht N hn)
    hr.smooth.continuous.continuousOn (fun _ _ => continuousOn_const)
  intro s hs
  refine ⟨heat_strict_kl hn one_pos hs.1, ?_⟩
  simpa only [viscosityRate, belowDiffusion_square, Nat.cast_ofNat] using hu _ hc hle s hs

theorem quadratic_line_chaos (ht : 0 < t) :
    let p := fun (N : ℕ) (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let G := FirstOrder.size r t
    let A := FirstOrder.quadraticGrowth lineKernel (1 / 2) 1 G
    let C := quadraticRateConstant 0 (1 / 4) A (2 * G) (1 / 2) t
    Tendsto (fun N => essentialKL (p N) r t) atTop (𝓝 0) ∧
      ∀ N, 0 < N → essentialKL (p N) r t ≤ ENNReal.ofReal (C / N) ∧
        ∀ k, 0 < k → essentialMarginalError k (p N) r t ≤
          ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N) := by
  intro p r G A C
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hF := (singularShear_current 1).1
  have hr := uniform_reference 2 t
  have heq := (lineKernel_theorem1 one_pos ht one_pos).2.1
  have hsol (N) (hn : 0 < N) : EntropySolution (p N) e (shearField singularProfile) 0
      lineKernel (belowDiffusion N) t := belowDiffusion_solution ht N hn
  have h0 (N) : particleKL (torusVolume 2) (p N 0) (r 0) = 0 := by
    simp [p, r, particleKL, densityKL, productDensity]
  have hu := corollary1_quadratic (r := r) ht one_pos one_pos e hk hd hF hr heq hsol
    belowDiffusion_tendsto (by simp only [h0]; exact tendsto_const_nhds)
  have hb := corollary1_quadratic_rate (r := r) ht (by norm_num : (0 : ℝ) < 1 / 2)
    one_pos e hk hd hF hr heq (fun _ hn => (belowDiffusion_range hn).1) hsol
    (H := 0) le_rfl (S := 1 / 4) (by norm_num) (fun N _ => by simp [h0])
    (fun N _ => (belowDiffusion_square N).le)
  refine ⟨hu.1, fun N hn => ?_⟩
  have he : ExchangeableOn (p N) t := ae_of_all _ fun _ _ => ae_eq_refl _
  simpa only [C, A, G, div_one, Nat.cast_ofNat] using And.intro (hb N hn).1 ((hb N hn).2 he)

end JabinWang.Checks
