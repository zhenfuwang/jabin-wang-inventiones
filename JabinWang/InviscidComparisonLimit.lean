import JabinWang.InviscidClosedFamily
import JabinWang.InviscidFree
import JabinWang.QuadraticLimit

/-!
# Large population limits for the closed bounds of Theorem 2
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

namespace Inviscid

variable {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
  {A L M U G R M' U' G' : ℝ}
  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

/-- At zero particle diffusion the quadratic comparison requires a
zero reference diffusion. The quotient extends continuously in this case. -/
theorem tendsto_mismatch (hν : Tendsto ν atTop (𝓝 τ)) (hz : τ = 0 → σ = 0) :
    Tendsto (fun N => mismatch σ (ν N)) atTop (𝓝 (mismatch σ τ)) := by
  by_cases he : τ = 0
  · simp only [hz he,mismatch_zero]
    exact hν.div_const 4
  exact ((hν.const_sub σ).pow 2).div (hν.const_mul 4) (mul_ne_zero (by norm_num) he)

private theorem tendsto_upper {a : ℕ → ℝ≥0∞} {B : ℝ≥0∞} {m : ℕ → ℝ} {C : ℝ}
    (h0 : Tendsto a atTop (𝓝 B)) (hm : Tendsto m atTop (𝓝 C)) (x : ℝ) :
    Tendsto (fun N => ENNReal.ofReal (Real.exp x) * (a N + 1 / N + ENNReal.ofReal (m N)))
      atTop (𝓝 (ENNReal.ofReal (Real.exp x) * (B + ENNReal.ofReal C))) := by
  have h := (h0.add tendsto_one_div_nat_ennreal).add (ENNReal.tendsto_ofReal hm)
  rw [add_zero] at h
  exact ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)

variable {B H : ℝ≥0∞} (ht : t ∈ Icc 0 T) (hν : Tendsto ν atTop (𝓝 τ))
  (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (s 0)) atTop (𝓝 B))
  (he : ∀ᶠ N in atTop, ClosedBounds (ρ N) (q N) s v M U G R σ (ν N) T)

include ht hν h0 he

theorem ClosedBounds.linear_comparison :
    ∃ a : ℕ → ℝ≥0∞, Tendsto a atTop
        (𝓝 (ENNReal.ofReal (Real.exp (M * R * t)) *
          (B + ENNReal.ofReal (M * (1 + R * t) * |σ - τ|)))) ∧
      ∀ᶠ N in atTop, particleKL (torusVolume d) (q N t) (v t) ≤ a N := by
  refine ⟨_,tendsto_upper h0 ((hν.const_sub σ).abs.const_mul (M * (1 + R * t))) _,?_⟩
  filter_upwards [he] with N hN
  have ha := hN.linear t ht
  dsimp only at ha
  rw [hN.initial] at ha
  exact ha

theorem ClosedBounds.quadratic_limit (hz : τ = 0 → σ = 0)
    (hl : Tendsto (fun N => particleKL (torusVolume d) (q N t) (v t)) atTop (𝓝 H)) :
    H ≤ ENNReal.ofReal (Real.exp (U * R * t)) *
      (B + ENNReal.ofReal (mismatch σ τ * G ^ 2 * t)) := by
  have hm := ((tendsto_mismatch hν hz).mul_const (G ^ 2)).mul_const t
  refine le_of_tendsto_of_tendsto hl (tendsto_upper h0 hm _) ?_
  have hp : ∀ᶠ N in atTop, ν N = 0 → σ = 0 := by
    by_cases hτ : τ = 0
    · exact Eventually.of_forall fun _ _ => hz hτ
    exact (hν.eventually (eventually_ne_nhds hτ)).mono fun _ h h' => (h h').elim
  filter_upwards [he,hp] with N hN hpos
  have ha := hN.quadratic hpos t ht
  dsimp only at ha
  rw [hN.initial] at ha
  exact (le_add_of_nonneg_right (zero_le (1 / (N : ℝ≥0∞)))).trans ha

omit h0 he in
theorem ClosedBounds.convergence
    (hi : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (s 0)) atTop (𝓝 0))
    (ha : ∀ᶠ N in atTop, ClosedBounds (ρ N) (q N) s v M U G R τ (ν N) T) :
    Tendsto (fun N => particleKL (torusVolume d) (q N t) (v t)) atTop (𝓝 0) := by
  obtain ⟨a,hA,ha'⟩ := linear_comparison ht hν hi ha
  simp only [sub_self,abs_zero,mul_zero,ENNReal.ofReal_zero,add_zero] at hA
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
    (Eventually.of_forall fun _ => zero_le _) ha'

end Inviscid

end JabinWang
