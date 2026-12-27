import JabinWang.ClosedProduction
import JabinWang.QuadraticEvolution

/-!
# The exact score identity before applying Young's inequality

Complete the square in (29) and retain the difference in (8).
The signed viscosity contribution involves the relative score. It
vanishes when the particle and reference diffusivities agree.
-/

namespace JabinWang
open MeasureTheory Set

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
  {q v : ℝ → Y → ℝ} {u b w : Fin N → ℝ × Y → E} {I H D : ℝ → ℝ}
  {σ σN s t : ℝ}

/-- The signed part of the completed square, before normalization by N. -/
noncomputable def scoreDiffusion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u b : Fin N → Ω → E) (σ σN : ℝ) : ℝ :=
  (σN - σ) * (scoreEnergy μ b - scoreCross μ u b) - σN * scoreEnergy μ (u - b)

/-- The exact remainder in (8) may be moved to the left side. -/
theorem WeakFieldStep.score_identity {C δ : ℝ} {J : WeakIntegrals}
    (h : WeakFieldStep m q v u b w I σ σN s C J)
    (hN : 0 < N) (h0 : EntropyEndpoint m (q 0) (v 0))
    (hd : logPairing m (q s) (q s) + δ =
      logPairing m (q 0) (q 0) - J.divF - J.divEmp / N -
        σN * scoreEnergy (particleLaw m q s) u) :
    normalizedRelativeEntropy N m (q s) (v s) + δ / N =
      normalizedRelativeEntropy N m (q 0) (v 0) + (∫ a in (0 : ℝ)..s, I a) +
        scoreDiffusion (particleLaw m q s) u b σ σN / N := by
  have hn := (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne'
  rw [normalizedRelativeEntropy_split h.endpoint, normalizedRelativeEntropy_split h0,
    ← add_div, sub_add_eq_add_sub, hd, h.test, ← h.interaction, h.by_parts,
    scoreDiffusion, scoreEnergy_sub h.particle h.reference]
  field_simp
  ring

/-- The two unnormalized score fields, the interaction per particle
and the exact equality for the normalized entropy H at every time. -/
structure ScoreEvolution (m : Measure Y) (q : ℝ → Y → ℝ)
    (u b : Fin N → ℝ × Y → E) (I H D : ℝ → ℝ) (σ σN t : ℝ) : Prop where
  particle : ∀ i, MemLp (u i) 2 (particleLaw m q t)
  reference : ∀ i, MemLp (b i) 2 (particleLaw m q t)
  interaction : IntervalIntegrable I volume 0 t
  continuous : ContinuousOn (fun s => H s + D s / N) (Icc 0 t)
  identity : ∀ s ∈ Icc 0 t, H s + D s / N =
    H 0 + (∫ a in (0 : ℝ)..s, I a) + scoreDiffusion (particleLaw m q s) u b σ σN / N

variable [SigmaFinite m]

theorem continuousOn_scoreDiffusion (ht : 0 ≤ t)
    (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw m q t))
    (hb : ∀ i, MemLp (b i) 2 (particleLaw m q t)) (σ σN : ℝ) :
    ContinuousOn (fun s => scoreDiffusion (particleLaw m q s) u b σ σN) (Icc 0 t) := by
  have he {a : Fin N → ℝ × Y → E} (ha : ∀ i, MemLp (a i) 2 (particleLaw m q t)) :
      ContinuousOn (fun s => scoreEnergy (particleLaw m q s) a) (Icc 0 t) :=
    continuousOn_finset_sum _ fun i _ => continuousOn_particleLaw_integral ht hm hp
      ((ha i).integrable_norm_pow (p := 2) (by decide))
  have hx : ContinuousOn (fun s => scoreCross (particleLaw m q s) u b) (Icc 0 t) :=
    continuousOn_finset_sum _ fun i _ => continuousOn_particleLaw_integral ht hm hp
      (integrable_score_inner (hu i) (hb i))
  exact (continuousOn_const.mul ((he hb).sub hx)).sub (continuousOn_const.mul
    (he (a := u - b) fun i => (hu i).sub (hb i)))

theorem ScoreEvolution.of_ae (ht : 0 < t)
    (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw m q t))
    (hb : ∀ i, MemLp (b i) 2 (particleLaw m q t))
    (hi : IntervalIntegrable I volume 0 t)
    (hc : ContinuousOn (fun s => H s + D s / N) (Icc 0 t))
    (ha : ∀ᵐ s ∂volume.restrict (Icc 0 t), H s + D s / N =
      H 0 + (∫ a in (0 : ℝ)..s, I a) + scoreDiffusion (particleLaw m q s) u b σ σN / N) :
    ScoreEvolution m q u b I H D σ σN t := by
  have hprim := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht.le] at hprim
  have hr := (continuousOn_const (c := H 0) |>.add hprim).add
    ((continuousOn_scoreDiffusion ht.le hm hp hu hb σ σN).div_const (N : ℝ))
  exact ⟨hu, hb, hi, hc, fun s hs => le_antisymm
    (le_of_ae_le_Icc ht hc.lowerSemicontinuousOn hr (ha.mono fun _ h => h.le) s hs)
    (le_of_ae_le_Icc ht hr.lowerSemicontinuousOn hc (ha.mono fun _ h => h.ge) s hs)⟩

end JabinWang
