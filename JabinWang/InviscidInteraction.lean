import JabinWang.InviscidEntropy
import JabinWang.DelortSpatial

/-!
# Spacetime control of the two pair terms in (43)

The observable is assembled before integration. This is important
for the odd case. The individual unsymmetrized products need not
belong to L¹ of the particle law.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set FirstOrder
open scoped ENNReal

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {A L B t s : ℝ}

noncomputable def interaction (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ)
    (r : ℝ → Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (z : ℝ × (Fin N → Cell d)) :=
  meanInteraction (fluctuation K D (r z.1) (g z.1)) z.2

noncomputable def pairRate (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (r : ℝ → Cell d → ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) (s : ℝ) :=
  (∫ x, ρ s x * interaction K D r g (s, x) ∂jointVolume N d) / N

private theorem weighted_row_measurable {V : (ℝ × Cell d) × Cell d → ℝ}
    (hr : Measurable (Function.uncurry r)) (hV : Measurable V) :
    Measurable (fun p : ℝ × Cell d => ∫ y, V (p, y) ∂law (r p.1)) := by
  have ht (p : ℝ × Cell d) : (∫ y, V (p, y) ∂law (r p.1)) =
      ∫ y, (ENNReal.ofReal (r p.1 y)).toReal * V (p, y) ∂torusVolume d := by
    rw [law, integral_withDensity_eq_integral_toReal_smul
      (hr.of_uncurry_left (x := p.1)).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    rfl
  simp_rw [ht]
  have hu : Measurable (fun p : (ℝ × Cell d) × Cell d => (p.1.1, p.2)) := by fun_prop
  have hm := (hr.comp hu).ennreal_ofReal.ennreal_toReal
  exact (hm.mul hV).stronglyMeasurable.integral_prod_right'.measurable

private theorem moving_pair_measurable (hk : IntegrableKernel K D)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2)) :
    Measurable (fun p : (ℝ × Cell d) × Cell d => pairField K D (g p.1.1) p.1.2 p.2) := by
  have hπ : Measurable (fun p : (ℝ × Cell d) × Cell d => p.1.2 - p.2) := by fun_prop
  unfold pairField
  refine Measurable.add (Finset.measurable_sum _ fun j _ => ?_) (hk.divergence.measurable.comp hπ)
  exact ((hk.measurable j).comp hπ).mul ((hg j).comp measurable_fst)

theorem mean_row_measurable (hk : IntegrableKernel K D)
    (hr : Measurable (Function.uncurry r))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2)) :
    Measurable (fun p : ℝ × Cell d => ∫ y, pairField K D (g p.1) p.2 y ∂law (r p.1)) :=
  weighted_row_measurable hr (moving_pair_measurable hk hg)

private theorem measurable_pair_sum {V : (ℝ × Cell d) × Cell d → ℝ}
    (hV : Measurable V) (N : ℕ) :
    Measurable (fun z : ℝ × (Fin N → Cell d) => ∑ i, ∑ j, V ((z.1, z.2 i), z.2 j)) := by
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have hπ : Measurable (fun z : ℝ × (Fin N → Cell d) => ((z.1, z.2 i), z.2 j)) := by fun_prop
  exact hV.comp hπ

private theorem centered_measurable {V : (ℝ × Cell d) × Cell d → ℝ}
    (hV : Measurable V) (hr : Measurable (Function.uncurry r)) :
    Measurable (fun p : (ℝ × Cell d) × Cell d => V p - ∫ y, V (p.1,y) ∂law (r p.1.1)) :=
  hV.sub ((weighted_row_measurable hr hV).comp measurable_fst)

theorem interaction_measurable (hk : IntegrableKernel K D)
    (hr : Measurable (Function.uncurry r))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2)) :
    Measurable (interaction K D r g (N := N)) := by
  have ha := centered_measurable (moving_pair_measurable hk hg) hr
  unfold interaction meanInteraction pairSum fluctuation rowFluctuation
  exact (measurable_pair_sum ha N).div_const _

structure MomentPath (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (r : ℝ → Cell d → ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) (A L B t : ℝ) : Prop where
  measurable : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2)
  slices : ∀ᵐ s ∂volume.restrict (Icc 0 t), ScoreSlice (r s) (g s) ∧ PairBounds K D (r s) (g s) A L B

theorem MomentPath.estimate (h : MomentPath K D r g A L B t)
    (hk : IntegrableKernel K D) (hr : Measurable (Function.uncurry r))
    (hN : 0 < N) (ht : 0 ≤ t) (hp : ProbabilityData ρ t)
    (he : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      EntropyEndpoint (jointVolume N d) (ρ s) (productDensity N (r s)))
    (hi : IntervalIntegrable (fun s => particleEntropy (torusVolume d) (ρ s) (r s)) volume 0 t) :
    Integrable (interaction K D r g) (particleLaw (jointVolume N d) ρ t) ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 t), |pairRate ρ K D r g s| ≤ coefficient d B * (A + L) *
      (particleEntropy (torusVolume d) (ρ s) (r s) + 1 / N)) := by
  have hs := h.slices.and (he.and hp.probability)
  refine ⟨hp.spacetime_of_bound ht (interaction_measurable hk hr h.measurable)
    (((hi.add (intervalIntegrable_const (c := 3 / (N : ℝ)))).const_mul
      (coefficient d B * (A + L) + 1)).mul_const (N : ℝ)) ?_, ?_⟩
  · filter_upwards [hs] with s hq
    have hi' := hq.1.2.spatial hq.1.1 hk hN hq.2.1 hq.2.2.2
    exact ⟨hi'.1, (div_le_iff₀ (by positivity : 0 < (N : ℝ))).mp hi'.2.1⟩
  · filter_upwards [hs] with s hq
    exact (hq.1.2.spatial hq.1.1 hk hN hq.2.1 hq.2.2.2).2.2

theorem pairRate_integral (hp : ProbabilityData ρ t) (hs : s ∈ Icc 0 t)
    (hi : Integrable (interaction K D r g) (particleLaw (jointVolume N d) ρ t)) :
    (∫ z, interaction K D r g z ∂particleLaw (jointVolume N d) ρ s) / N =
      (∫ q in (0 : ℝ)..s, pairRate ρ K D r g q) ∧
      IntervalIntegrable (pairRate ρ K D r g) volume 0 s := by
  have he := hp.spacetime_integral hs (hi.mono_measure (particleLaw_mono _ ρ hs.2))
  refine ⟨?_, he.2.div_const _⟩
  unfold pairRate jointVolume
  rw [he.1, intervalIntegral.integral_div]

end JabinWang.Inviscid
