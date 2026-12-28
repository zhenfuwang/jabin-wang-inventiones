import JabinWang.PeriodicCoordinateResolution
import JabinWang.ImageEntropy

/-!
# Recovering all coordinates from exact entropy duality
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d} {u v : Config N m → ℝ}
  {ε : ℝ} {i : Fin N} {j : Fin d}

/-- The coordinates outside the selected list are jointly uniform
and independent of the complete retained configuration. -/
def UniformComplement (c : Fin m ↪ Fin d) (p : Config N d → ℝ) : Prop :=
  ∃ u : Config N m → ℝ, Measurable u ∧ (∀ y, 0 ≤ u y) ∧
    (∫ y, u y ∂base N m) = 1 ∧ p =ᵐ[base N d] fun x => u (project c x)

theorem UniformComplement.determines (h : UniformComplement c p) :
    DeterminesEntropy (Retained c) p := by
  obtain ⟨_,hm,hp,hi,he⟩ := h
  exact determines_retained c hm hp hi he

theorem UniformComplement.congr (h : UniformComplement c p) (he : p =ᵐ[base N d] q) :
    UniformComplement c q := by
  obtain ⟨u,hm,hp,hi,hu⟩ := h
  exact ⟨u,hm,hp,hi,he.symm.trans hu⟩

theorem UniformComplement.average (h : UniformComplement c p) (h' : UniformComplement c q) :
    UniformComplement c (halfSum p q) := by
  obtain ⟨u,hm,hp,hi,hu⟩ := h
  obtain ⟨v,hn,hq,hj,hv⟩ := h'
  refine ⟨halfSum u v,(hm.add hn).div_const _,fun y =>
    div_nonneg (add_nonneg (hp y) (hq y)) (by norm_num),halfSum_mass hi hj,?_⟩
  filter_upwards [hu,hv] with x hx hy
  simp only [halfSum,hx,hy]

theorem loss_of_projection (h : DensityImage (base N d) (base N m) (project c) p u)
    (hi : FiniteEntropyDensity (base N d) p) :
    (∫ x, ‖p x - u (project c x)‖ ∂base N d)^2 ≤
      2 * (entropyIntegral p - entropyIntegral u) := by
  rw [entropyIntegral_eq hi.mass hi.finite,entropyIntegral_eq h.normalized (h.entropy hi).1.finite]
  exact h.loss hi

/-- A test on the full space which only uses the retained coordinates
cannot see more entropy than the marginal in those coordinates. -/
theorem retained_bound (h : DensityImage (base N d) (base N m) (project c) p u)
    (hi : FiniteEntropyDensity (base N d) p) (hf : JointPeriodicTest φ) (hr : Retained c φ) :
    entropyTest (base N d) p (fun _ => 1) φ ≤ entropyIntegral u := by
  have hu := (h.entropy hi).1
  have hv := fill_test c hf
  have ht := h.test hv.1.continuous.measurable
  simp only [hr.factor] at ht
  rw [ht,entropyIntegral_eq hu.mass hu.finite]
  simpa only [div_one] using entropyTest_le hu.nonneg
    (ae_of_all (base N m) fun _ => (zero_lt_one : (0:ℝ) < 1)) hu.mass (by simp)
    (by simpa only [div_one] using hu.finite) hv.1.continuous.measurable hv.2.2

theorem DeterminesEntropy.projection (ha : DeterminesEntropy (Retained c) p)
    (h : DensityImage (base N d) (base N m) (project c) p u)
    (hi : FiniteEntropyDensity (base N d) p) :
    p =ᵐ[base N d] fun x => u (project c x) := by
  have hb := ha (entropyIntegral u) fun _ => retained_bound h hi
  have hz := loss_of_projection h hi
  have he : (∫ x, ‖p x - u (project c x)‖ ∂base N d) = 0 := by
    nlinarith only [hz,hb]
  have hv := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    (hi.integrable.sub (integrable_of_integral_eq_one h.dominated.mass')).norm).mp he
  exact hv.mono fun x hx => sub_eq_zero.mp (norm_eq_zero.mp hx)

theorem retained_iff (c : Fin m ↪ Fin d) (hm : Measurable p)
    (hi : FiniteEntropyDensity (base N d) p) :
    DeterminesEntropy (Retained c) p ↔ UniformComplement c p := by
  obtain ⟨u,hu⟩ := density_image (project_measure c) hm hi.nonneg hi.mass
  exact ⟨fun h => ⟨u,hu.measurable,hu.positive,hu.normalized,h.projection hu hi⟩,
    UniformComplement.determines⟩

end PeriodicFlow

end JabinWang
