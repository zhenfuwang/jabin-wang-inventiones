import JabinWang.ScoreDissipation

/-!
# A common diffusion inequality for both versions of Theorem 1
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

variable {D m : ℝ}

/-- D units of relative Fisher information are available to absorb
the interaction. The price per unit of reference information is m. -/
structure Damping (σ τ D m : ℝ) : Prop where
  le : D ≤ τ
  nonneg : 0 ≤ m
  square : (σ-τ)^2 ≤ 4 * (τ-D) * m

theorem quadratic (σ : ℝ) (ht : 0 < τ) :
    Damping σ τ (diffusionWeight σ τ) ((σ-τ)^2 / (2*τ)) := by
  unfold diffusionWeight
  split
  · subst σ
    exact ⟨le_rfl, by simp, by simp⟩
  · refine ⟨by linarith, by positivity, le_of_eq ?_⟩
    rw [show 4 * (τ - τ/2) = 2*τ by ring, mul_div_cancel₀ _ (by positivity)]

theorem linear (hle : σ ≤ τ) : Damping σ τ σ (|σ-τ| / 4) := by
  refine ⟨hle, by positivity, le_of_eq ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  ring

theorem Damping.score {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : Fin N → X → E} (h : Damping σ τ D m)
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ) :
    scoreDiffusion μ u v σ τ + D * scoreEnergy μ (u-v) ≤ m * scoreEnergy μ v := by
  have he := scoreEnergy_nonneg μ v
  have hs := h.square
  rcases h.le.eq_or_lt with hd | hd
  · subst D
    rw [sub_self, mul_zero, zero_mul] at hs
    have hst : σ = τ := by nlinarith
    subst σ
    simpa only [scoreDiffusion, sub_self, zero_mul, zero_sub, neg_add_cancel] using
      mul_nonneg h.nonneg he
  have hδ : 0 < 2 * (τ - D) := mul_pos two_pos (sub_pos.mpr hd)
  have hy := scoreCross_young (a := u - v) (b := fun i x => (σ - τ) • v i x)
    hδ (fun i => (hu i).sub (hv i)) (fun i => (hv i).const_smul _)
  have hb : scoreEnergy μ (fun i x => (σ - τ) • v i x) = (σ - τ) ^ 2 * scoreEnergy μ v := by
    simp only [scoreEnergy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul,
      Finset.mul_sum]
  have hx : scoreCross μ (u - v) (fun i x => (σ - τ) • v i x) =
      (σ - τ) * scoreCross μ (u - v) v := by
    simp only [scoreCross, real_inner_smul_right, integral_const_mul, Finset.mul_sum]
  have hm : (σ-τ)^2 / (2 * (2 * (τ-D))) ≤ m := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (2 * (τ-D)))]
    linarith only [hs]
  rw [hb, hx, scoreCross_relative hu hv,
    mul_div_right_comm ((σ-τ)^2) (scoreEnergy μ v)] at hy
  unfold scoreDiffusion
  linarith only [hy, mul_le_mul_of_nonneg_right hm he]

theorem Damping.bound (h : Damping σ τ D m) (hN : 0 < N) (hs : 0 ≤ s)
    (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x)
    (hn : ∀ a ∈ Icc 0 s, (∫ x, q a x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) q s))
    (hw : ∀ i, MemLp (w i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) q s))
    (hb : ∀ i a, a ∈ Icc 0 s → ∀ x, ‖w i (a,x)‖ ≤ G) :
    let ν := Measure.pi (fun _ : Fin N => torusVolume d)
    scoreDiffusion (particleLaw ν q s) u w σ τ / N + D * relativeInformation ν q u w s ≤
      m * G ^ 2 * s := by
  intro ν
  have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [relativeInformation, ← mul_div_assoc, ← add_div, div_le_iff₀ hn']
  have hi := scoreEnergy_le_of_bound hs hm hp hn hw hb
  linarith only [h.score hu hw, mul_le_mul_of_nonneg_left hi h.nonneg]

end RoughReference

end JabinWang
