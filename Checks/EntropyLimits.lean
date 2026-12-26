import JabinWang.EntropyTraces

/-!
# Checks for entropy duality and time traces
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter
open scoped Topology

/-- One atom has zero particle density but positive reference mass.
Bounded tests still approach the exact relative entropy log 2. -/
example {a : ℝ} (ha : a < Real.log 2) :
    let μ := Measure.dirac (0 : ℝ) + Measure.dirac 1
    let p := fun x : ℝ => if x = 0 then (1 : ℝ) else 0
    let q := fun _ : ℝ => (1 : ℝ) / 2
    ∃ φ : ℝ → ℝ, Measurable φ ∧ (∃ C, ∀ x, |φ x| ≤ C) ∧ a < entropyTest μ p q φ := by
  intro μ p q
  have hi (f : ℝ → ℝ) (x : ℝ) : Integrable f (Measure.dirac x) :=
    integrable_dirac (by finiteness)
  have hint (f : ℝ → ℝ) : (∫ x, f x ∂μ) = f 0 + f 1 := by
    rw [integral_add_measure (hi f 0) (hi f 1), integral_dirac, integral_dirac]
  refine exists_entropyTest_gt (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) ?_ ?_
    (integrable_add_measure.mpr ⟨hi _ _, hi _ _⟩) ?_ measurable_const ?_
  · unfold p
    split <;> simp
  · norm_num [q]
  · rw [hint]
    norm_num [p]
  · rw [hint]
    norm_num [q]
  · exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  · rw [hint]
    simpa [p, q] using ha

/-- The ordering of two particles is a discontinuous joint observable.
A single uniform bound suffices for all its smooth periodic approximants. -/
example {d : ℕ} (j : Fin d) :
    let φ := fun x : Fin 2 → Cell d => if x 0 j < x 1 j then (1 : ℝ) else 0
    ∃ ψ : ℕ → (Fin 2 → Cell d) → ℝ, (∀ n, JointPeriodicTest (ψ n)) ∧
      (∃ C, ∀ n x, |ψ n x| ≤ C) ∧
      ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => torusVolume d),
        Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) := by
  intro φ
  have hm (i : Fin 2) : Measurable (fun x : Fin 2 → Cell d => x i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  refine exists_jointPeriodicTest_seq
    (Measurable.ite (measurableSet_lt (hm 0) (hm 1)) measurable_const measurable_const)
    ⟨1, fun x => ?_⟩
  unfold φ
  split <;> simp

/-- For a uniform reference, a bound tending to zero at the terminal
time forces zero terminal entropy even if that time is exceptional. -/
example {d N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {t K : ℝ}
    (h : EntropyTraces ρ (fun _ _ => 1) t) (hN : 0 < N) (ht : 0 < t)
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleEntropy (torusVolume d) (ρ s) (fun _ => 1) ≤ K * (t - s)) :
    particleEntropy (torusVolume d) (ρ t) (fun _ => 1) = 0 := by
  have hmem := right_mem_Icc.mpr ht.le
  obtain ⟨hfin, hle⟩ := h.extend (B := fun s => K * (t - s)) hN ht (by fun_prop) hi hb t hmem
  have hp : FiniteEntropyDensity (Measure.pi fun _ => torusVolume d) (ρ t) :=
    ⟨ae_of_all _ (h.nonneg t), h.mass t hmem, by simpa [productDensity] using hfin⟩
  refine le_antisymm (by simpa using hle) ?_
  simpa [particleEntropy, normalizedRelativeEntropy, productDensity, normalizedEntropy]
    using hp.normalizedEntropy_nonneg N

end JabinWang.Checks
