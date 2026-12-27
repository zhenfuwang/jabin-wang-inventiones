import JabinWang.PeriodicOneSite
import JabinWang.PeriodicGrowth
import JabinWang.MarginalSquareRate
import JabinWang.PeriodicParticle

/-!
# Second-order marginal bounds from a smooth particle equation
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k : ℕ}

theorem Equation.marginal_bounds (h : Equation ρ b σ T) (hσ : 0 < σ) (hr : 0 ≤ r)
    (hd : ∀ x, -r ≤ divergence b x) (h₀ : ρ 0 =ᵐ[base N d] fun _ => 1)
    (hz : ∀ z : Cell d, ∀ a, Function.Periodic (b a) (fun _ => z))
    {D : ℝ} (hD : normSq (divergence b) ≤ D) (ht : t ∈ Icc 0 T)
    (hex : ExchangeableDensity (torusVolume d) (ρ t)) (hN : 1 < N)
    (a : Fin k ↪ Fin N) :
    let m := marginalDensity (torusVolume d) a (ρ t)
    let R := envelope r D T * min t 1 * (k / N : ℝ)
    MemLp m 2 (base k d) ∧ normSq (fun x => m x - 1) ≤ R^2 ∧
      eLpNorm (m - fun _ => 1) 1 (base k d) ≤ ENNReal.ofReal R ∧
      absoluteKL (base k d) m ≤ ENNReal.ofReal (R^2) := by
  obtain ⟨hi,hb⟩ := h.uniform_bound hσ hr hd h₀ hD ht
  have he := h.uniform_one hσ hr hd h₀ hz ht
  have hm := h.measurable t ht
  have hh := h.mass t ht
  exact ⟨CoordinateProjection.marginal_memLp a hm hi,
    hex.marginal_square_rate hm hi hh he hN a hb,
    hex.marginal_rates hm hi (ae_of_all _ (h.nonneg t ht)) hh he hN a
      (mul_nonneg (envelope_pos _ _ _).le (le_min ht.1 zero_le_one)) hb⟩

theorem particle_periods {K : Fin d → Cell d → ℝ}
    (hb : ∀ (i : Fin N) (j : Fin d) x, b (i,j) x = particleRow (K j) i (0,x))
    (z : Cell d) (a : Axis N d) : Function.Periodic (b a) (fun _ => z) := by
  obtain ⟨i,j⟩ := a
  intro x
  simp only [hb,particleRow,empiricalRowMean,Pi.add_apply,add_sub_add_right_eq_sub]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × Config N d → E} {e : Fin d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B θ : ℝ}

theorem particle_bounds (hT : 0 < T) (hk : KernelSplit κ 0 K B) (he : Orthonormal ℝ e)
    (hb : ∀ a, JointPeriodicTest (b a))
    (hrow : ∀ (i : Fin N) (j : Fin d) x, b (i,j) x = particleRow (K j) i (0,x))
    (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 κ θ σ T)
    (hσ : 0 < σ) (hr : 0 ≤ r) (hd : ∀ x, -r ≤ divergence b x)
    {D : ℝ} (hD : normSq (divergence b) ≤ D) (ht : t ∈ Icc 0 T)
    (hN : 1 < N) (a : Fin k ↪ Fin N) :
    let m := marginalDensity (torusVolume d) a (ρ t)
    let R := envelope r D T * min t 1 * (k / N : ℝ)
    MemLp m 2 (base k d) ∧ normSq (fun x => m x - 1) ≤ R^2 ∧
      eLpNorm (m - fun _ => 1) 1 (base k d) ≤ ENNReal.ofReal R ∧
      absoluteKL (base k d) m ≤ ENNReal.ofReal (R^2) :=
  (of_particles hT hk he hb hrow hp).marginal_bounds hσ hr hd hp.initial_law
    (particle_periods hrow) hD ht (hp.symmetric (fun _ => ae_eq_refl _) t ht) hN a

end PeriodicFlow

end JabinWang
