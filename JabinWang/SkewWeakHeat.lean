import JabinWang.SkewLogParts

/-!
# Divergence paths with a bounded skew coefficient
-/

namespace JabinWang

open MeasureTheory Filter Set Inviscid
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

namespace Potential

variable (A : Potential d)

theorem flux_measurable (hm : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2))
    (σ : ℝ) (j : Fin d) : Measurable (fun z : ℝ × Cell d => A.flux σ g z.1 j z.2) :=
  (measurable_const.mul (hm j)).add
    (Finset.measurable_sum _ fun k _ => ((A.measurable j k).comp measurable_snd).mul (hm k))

theorem regular (hg : RegularGradient g C t) (σ : ℝ) :
    RegularGradient (A.flux σ g) (A.limitBound σ C) t :=
  ⟨A.flux_measurable hg.measurable σ,fun s hs => A.act_bound (hg.bound s hs) σ⟩

theorem limit (hg : GradientLimit u g C t) (σ : ℝ) :
    GradientLimit (fun n => A.flux σ (u n)) (A.flux σ g) (A.limitBound σ C) t := by
  refine ⟨fun n => A.regular (hg.seq n) σ,A.regular hg.limit σ,?_⟩
  filter_upwards [hg.tendsto] with z hz
  intro j
  exact ((hz j).const_mul σ).add (tendsto_finset_sum _ fun k _ =>
    (hz k).const_mul (A.coeff j k z.2))

/-- The original heat source for the logarithm survives the addition
of the skew field. Its norm bound therefore has no skew contribution. -/
theorem log_path (he : Orthonormal ℝ e) (hp : LipschitzTest p a g C) (hc : 0 < c)
    (hl : ∀ z, c ≤ p z) (hs : ∀ s, RegularSlice (fun x => p (s,x)) (g s) c C)
    (hw : DivergencePath (A.flux σ g) (fun z => a z - b z) (A.limitBound σ C) t) :
    DivergencePath (A.flux σ (quotientGradient p g))
      (fun z => a z / p z - logHeat e σ p b g z) (A.limitBound σ (C/c)) t := by
  have hu := hp.log hc hl
  have hr := A.regular (t := t) (g := quotientGradient p g) (C := C/c)
    ⟨hu.measurable,fun s _ j x => hu.bound j s x⟩ σ
  refine ⟨hr.measurable,hr.bound,?_⟩
  filter_upwards [hw.slices] with s hd
  have heq : (fun x => a (s,x) / p (s,x) - logHeat e σ p b g (s,x)) =
      fun x => (a (s,x) - b (s,x)) / p (s,x) - σ * ∑ j, (g s j x / p (s,x))^2 := by
    funext x
    rw [logHeat,power_eq he]
    simp only [quotientGradient,sub_div,sub_add_eq_sub_sub]
  rw [heq]
  exact A.log_divergence (hs s) hc hd

end Potential

end Skew

end

end JabinWang
