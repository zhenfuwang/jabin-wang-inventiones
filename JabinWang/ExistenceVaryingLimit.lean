import JabinWang.ExistenceAbsoluteLimit

/-!
# Testing converging populations against varying bounded coefficients
-/

namespace JabinWang
noncomputable section

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T K C ε : ℝ} {U : Ultrafilter ℕ} {v : Population N d T}
  {q : ℕ → Population N d T} {b g : SpaceTime N d → ℝ}

private theorem close_integral {w : Population N d T} (hb : MemLp b ∞ (region N d T))
    (hg : Integrable (fun z => b z - g z) (law w T) ∧
      (∫ z, ‖b z - g z‖ ∂law w T) ≤ ε) :
    Integrable g (law w T) ∧ dist (∫ z, b z ∂law w T) (∫ z, g z ∂law w T) ≤ ε := by
  have hi := integrable_law_top w le_rfl hb
  have hj : Integrable g (law w T) := by
    have h := hi.sub hg.1
    change Integrable (fun z => b z - (b z - g z)) _ at h
    simpa only [sub_sub_cancel] using h
  refine ⟨hj,?_⟩
  rw [dist_eq_norm, ← integral_sub hi hj]
  exact (norm_integral_le_integral_norm _).trans hg.2

/-- Approximation in the first moment uniformly over the whole family
is sufficient for a diagonal limit. Only the approximations have to
belong to the dual space used by the compactness argument. -/
theorem PopulationLimit.varying {u : ℕ → SpaceTime N d → ℝ} (h : PopulationLimit U q v)
    (hU : (U : Filter ℕ) ≤ atTop)
    (hu : ∀ n, MemLp (u n) ∞ (region N d T))
    (hm : ∀ n, Measurable (fun z => u n z - g z))
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i,
      Integrable (fun z => u n z - g z) (law (q i) T) ∧
        (∫ z, ‖u n z - g z‖ ∂law (q i) T) ≤ ε) :
    Integrable g (law v T) ∧
    Tendsto (fun n => ∫ z, u n z ∂law (q n) T) U (𝓝 (∫ z, g z ∂law v T)) := by
  constructor
  · obtain ⟨n,hn⟩ := (ha 1 one_pos).exists
    exact (close_integral (hu n) (h.absolute (hm n) hn)).1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨m,hₘ⟩ := (ha _ hδ).exists
  have hv := (close_integral (hu m) (h.absolute (hm m) hₘ)).2
  have he := Metric.tendsto_nhds.mp (h.integral (hu m)) _ hδ
  let A (w : Population N d T) (b : SpaceTime N d → ℝ) := ∫ z, b z ∂law w T
  filter_upwards [he, (ha _ hδ).filter_mono hU] with n hn hₙ
  have h₁ := (close_integral (hu n) (hₙ n)).2
  have h₂ := (close_integral (hu m) (hₘ n)).2
  refine (dist_triangle (A (q n) (u n)) (A (q n) g) (A v g)).trans_lt ?_
  have h₃ := dist_triangle4 (A (q n) g) (A (q n) (u m)) (A v (u m)) (A v g)
  rw [dist_comm (A (q n) g) (A (q n) (u m))] at h₃
  dsimp only [A] at h₃ ⊢
  linarith only [h₁,h₂,h₃,hv,hn]

end Existence

end

end JabinWang
