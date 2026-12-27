import JabinWang.ComparisonBounded
import JabinWang.ComparisonApproximation
import JabinWang.RowApproximation

/-!
# Sampling a bounded reference score at particles and at independent points
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open FirstOrder

abbrev State (N d : ℕ) := ℝ × (Fin N → Cell d)

variable {μ : Measure (State N d)}

theorem BoundedLimit.lift {a : State N d → ℝ} {v : ℕ → State N d → ℝ}
    (h : BoundedLimit μ v a) :
    BoundedLimit (μ.prod (torusVolume d)) (fun n z => v n z.1) (fun z => a z.1) := by
  obtain ⟨C, hc⟩ := h.bounded
  exact ⟨fun n => (h.measurable n).comp measurable_fst, ⟨C, fun n z => hc n z.1⟩,
    Measure.quasiMeasurePreserving_fst.ae h.tendsto⟩

theorem average_eq (hp : RegularDensity p g c B C) (hc : 0 < c)
    (t) (a : Cell d → ℝ) :
    (∫ x, a x ∂law (Function.curry p t)) = ∫ x, p (t,x) * a x ∂torusVolume d := by
  simp only [law, Function.curry]
  rw [integral_withDensity_eq_integral_toReal_smul
    (hp.slices t).continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hc.le.trans (hp.lower (t,x))), smul_eq_mul]

namespace Approximation

variable (h : Approximation vₙ gₙ p g c B C t)
include h

theorem at_particle (q : ℝ → (Fin N → Cell d) → ℝ) (hs : s ∈ Icc 0 t)
    (i : Fin N) (j : Fin d) :
    BoundedLimit (particleLaw (jointVolume N d) q s)
      (fun n z => quotientGradient (vₙ n) (gₙ n) z.1 j (z.2 i))
      (fun z => quotientGradient p g z.1 j (z.2 i)) := by
  refine ⟨fun n => ((h.scores.seq n).measurable j).comp (timePosition_measurable i),
    ⟨C/c, fun n z => quotient_bound h.positive ((h.seq n).lower (z.1,z.2 i))
      (((h.seq n).slices z.1).bound j _)⟩, ?_⟩
  exact (particleLaw_ae_cell q hs h.scores.tendsto).mono fun _ hz => hz i j

theorem at_cell (q : ℝ → (Fin N → Cell d) → ℝ) (hs : s ∈ Icc 0 t) (j : Fin d) :
    BoundedLimit ((particleLaw (jointVolume N d) q s).prod (torusVolume d))
      (fun n z => quotientGradient (vₙ n) (gₙ n) z.1.1 j z.2)
      (fun z => quotientGradient p g z.1.1 j z.2) := by
  let π : State N d × Cell d → ℝ × Cell d := fun z => (z.1.1,z.2)
  have hm : Measurable π := measurable_fst.fst.prodMk measurable_snd
  refine ⟨fun n => ((h.scores.seq n).measurable j).comp hm,
    ⟨C/c, fun n z => quotient_bound h.positive ((h.seq n).lower (π z))
      (((h.seq n).slices z.1.1).bound j _)⟩, ?_⟩
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun
    (fun n => ((h.scores.seq n).measurable j).comp hm) ((h.scores.limit.measurable j).comp hm))).mpr
  filter_upwards [particleLaw_ae_first q hs (Measure.ae_ae_of_ae_prod h.scores.tendsto)] with z hz
  exact hz.mono fun _ hy => hy j

/-- Integrate a bounded coefficient in one additional variable, with
a different probability density at every approximation index. -/
theorem average {V : ℕ → State N d × Cell d → ℝ} {A : State N d × Cell d → ℝ}
    (hu : BoundedLimit (μ.prod (torusVolume d)) V A) :
    BoundedLimit μ
      (fun n z => ∫ x, V n (z,x) ∂law (Function.curry (vₙ n) z.1))
      (fun z => ∫ x, A (z,x) ∂law (Function.curry p z.1)) := by
  let π : State N d × Cell d → ℝ × Cell d := fun z => (z.1.1,z.2)
  have hm : Measurable π := measurable_fst.fst.prodMk measurable_snd
  have hd : BoundedLimit (μ.prod (torusVolume d)) (fun n => vₙ n ∘ π) (p ∘ π) :=
    ⟨fun n => (h.seq n).continuous.measurable.comp hm,
      ⟨B, fun n z => (h.seq n).bounded (π z)⟩, ae_of_all _ fun z => h.values (π z)⟩
  simp only [average_eq (h.seq _) h.positive, average_eq h.limit h.positive]
  exact (hd.mul hu).average

end Approximation

end RoughReference

end JabinWang
