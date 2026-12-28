import JabinWang.ShearFamilyRate
import JabinWang.ShearTiltedThreshold

/-!
# Uniform-in-time chaos at every sublinear order for a singular shear
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

variable {m N : ℕ} {T σ c B C : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ} {κ : KernelDistribution (m+1)}
  {p : ∀ N, State N m → ℝ} {ρ : ∀ N, ℝ → State N m → ℝ}
  {w : ∀ N, Fin N → Slab N m → E}
  {r v : ℝ → Cell (m+1) → ℝ} {τ : ℕ → ℝ}

variable {e₀ : OrthonormalBasis (Fin (m+1)) ℝ E}

open Real

variable {θ H : ℝ}

variable {a b t : ℝ}

theorem tilted_KL (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ N, 0 < N →
      particleKL (torusVolume (m+1)) (tilted N m b) (fun _ => 1) ≤ ENNReal.ofReal (H / N) := by
  let u := modulated (density (m := m) b)
  have hf := modulated_finite (density_measurable m b) (finite hm hb hd)
  have hc : absoluteKL (torusVolume (m+1)) u ≠ ⊤ :=
    (absoluteKL_formula hf.nonneg hf.mass).1.mpr hf.finite
  refine ⟨_,ENNReal.toReal_nonneg (a := absoluteKL (torusVolume (m+1)) u),fun N hN => ?_⟩
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hN),ENNReal.ofReal_toReal hc,
    ENNReal.ofReal_natCast]
  exact randomLabel_particleKL hN (modulated_measurable (density_measurable m b))
    (modulated_nonneg (density_nonneg hm hb hd)) hf

theorem tilted_family_iff (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (ha : 0 ≤ a) (ha' : a < m) (ht : 0 < t)
    (hT : 0 < T) (hτ : ∀ N, 0 < N → 0 < τ N) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hdiv : NegSobolev (kernelDiv κ)) (hp : Parallel κ) :
    (∃ ρ w, Family (fun N => tilted N m b) ρ w e (profile t a) κ T τ) ↔
      a + b < (m : ℝ) + 2 := by
  have hm' : 0 < m := by omega
  have hF := profile_divergence hm' ha' e.orthonormal t
  have hi (N : ℕ) (hN : 0 < N) : Admissible (tilted N m b) (profile t a) 1 1 ↔
      a + b < (m : ℝ) + 2 :=
    (tilted_admissible hm' hb hd).trans (initial_admissible hN hm hb hd ha ha' ht)
  rw [family_iff hT hτ e hk hdiv hp hF (fun N hN => (tilted_finite hN hm' hb hd).1)]
  exact ⟨fun h => (hi 1 one_pos).mp (h 1 one_pos),fun h N hN => (hi N hN).mpr h⟩

/-- The shear may be outside the multiplier class. Even in that case,
a positive lower bound on the viscosities suffices for sublinear chaos
throughout the entire existence regime of these initial data. -/
theorem tilted_chaos (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (ha : 0 ≤ a) (ha' : a < m) (ht : 0 < t) (hab : a + b < (m : ℝ) + 2)
    (hT : 0 < T) (hθ : 0 < θ) (hτ : ∀ N, 0 < N → θ ≤ τ N)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hdiv : NegSobolev (kernelDiv κ)) (hp : Parallel κ) :
    ∃ ρ w, Family (fun N => tilted N m b) ρ w e (profile t a) κ T τ ∧
      Tendsto (fun N => intervalKL (ρ N) (fun _ _ => 1) T) atTop (𝓝 0) ∧
      ∀ j : ℕ → ℕ, (∀ᶠ N in atTop, 0 < j N) →
        Tendsto (fun N => (j N : ℝ) / N) atTop (𝓝 0) →
        Tendsto (fun N => intervalMarginalError (j N) (ρ N) (fun _ _ => 1) T) atTop (𝓝 0) := by
  have hm' : 0 < m := by omega
  obtain ⟨ρ,w,h⟩ := (tilted_family_iff hm hb hd ha ha' ht hT
    (fun N hN => hθ.trans_le (hτ N hN)) e hk hdiv hp).mpr hab
  obtain ⟨H,hH,hi⟩ := tilted_KL hm' hb hd
  exact ⟨ρ,w,h,h.sublinear hk hdiv (profile_divergence hm' ha' e.orthonormal t)
    hθ hτ hH hi (Eventually.of_forall fun N => tilted_symmetric N m b)⟩

end

end Shear

end JabinWang
