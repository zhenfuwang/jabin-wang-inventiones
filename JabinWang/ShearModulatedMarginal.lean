import JabinWang.ShearLongitudinal

/-!
# Longitudinal modulation leaves every transverse marginal unchanged
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {T σ θ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}
  {κ : KernelDistribution (m+1)}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}

open Real Waves

variable {a b : ℝ} {u : Cell m → ℝ}

theorem modulated_moment (hu : Measurable u) (hf : FiniteEntropyDensity (torusVolume m) u)
    {ψ : Cell m → ℝ} (hψ : PeriodicTest ψ) (i : Fin N) :
    moment (randomLabel N (modulated u)) i ψ =
      moment (randomLabel N (u ∘ transverse)) i ψ := by
  have ht := transverse_preserving m
  have hr := hψ.1.continuous.measurable
  have hi : Integrable ψ (torusVolume m) := by
    simpa using hψ.integrable_mul_right (integrable_const (1 : ℝ))
  have hi' := hψ.integrable_mul_right hf.integrable
  have hf' := ht.integrable_comp_of_integrable hi'
  have hv := (modulation_test m).integrable_mul_right hf'
  have he : (fun x => modulated u x * ψ (transverse x)) =
      fun x => (u (transverse x) * ψ (transverse x)) * modulation x := by
    funext x
    exact mul_right_comm _ _ _
  have hm : Integrable (fun x => modulated u x * ψ (transverse x)) (torusVolume (m+1)) :=
    he.symm ▸ hv
  have hc := (randomLabel_pairing (modulated_measurable hu) (modulated_finite hu hf).integrable
    (hr.comp ht.measurable) (ht.integrable_comp_of_integrable hi) hm i).2
  have hc' := (randomLabel_pairing (hu.comp ht.measurable) (ht.integrable_comp_of_integrable
    hf.integrable) (hr.comp ht.measurable) (ht.integrable_comp_of_integrable hi) hf' i).2
  refine hc.trans (Eq.trans ?_ hc'.symm)
  have ha := transverse_modulation (hu.mul hr) hi'
  have hb := integral_preserving ht (hu.mul hr)
  simp only [Function.comp_apply] at ha hb ⊢
  rw [he,ha,hb,(modulated_finite hu hf).mass,integral_preserving ht hu,hf.mass]

theorem modulated_site (hu : Measurable u) (hn : ∀ y, 0 ≤ u y)
    (hf : FiniteEntropyDensity (torusVolume m) u) (i : Fin N) :
    site i (randomLabel N (modulated u)) = site i (randomLabel N (u ∘ transverse)) := by
  have hN := Fin.pos i
  have ht := transverse_preserving m
  have h₁ := modulated_measurable hu
  have h₂ := hu.comp ht.measurable
  have hm := (randomLabel_integral hN h₁ (modulated_finite hu hf).integrable).trans
    (modulated_finite hu hf).mass
  have hm' := (randomLabel_integral hN h₂ (ht.integrable_comp_of_integrable hf.integrable)).trans
    ((integral_preserving ht hu).trans hf.mass)
  exact site_unique (randomLabel_measurable N h₁) (randomLabel_measurable N h₂)
    (ae_of_all _ (randomLabel_nonneg (modulated_nonneg hn)))
    (ae_of_all _ (randomLabel_nonneg (fun x => hn (transverse x)))) hm hm' i
    (fun n => modulated_moment hu hf (waveC_test n) i)
    (fun n => modulated_moment hu hf (waveS_test n) i)

end

end Shear

end JabinWang
