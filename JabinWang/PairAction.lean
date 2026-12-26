import JabinWang.RegularizedRows

/-!
# Pairing the particle law with K and its divergence

The limit defining the scalar action uses only the distribution. Its
existence and value follow from any bounded split by transferring the
derivatives at each positive scale and passing to the limit in each row.
-/

namespace JabinWang
open MeasureTheory Finset Filter
open scoped Topology

variable {N d : ℕ}

/-- The interaction with a scalar weight, evaluated by omitting the
diagonal before taking the regularization limit. -/
noncomputable def particleAction {ι : Type*} (μ : Measure (ℝ × (Fin N → Cell d)))
    (κ : CellAction d ι) (j : ι) (i : Fin N) (b : ℝ × (Fin N → Cell d) → ℝ) : ℝ :=
  limUnder atTop (fun n => pairRow μ i b (regularizedAction κ j n))

variable {μ : Measure (ℝ × (Fin N → Cell d))}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K : ℝ} {b : ℝ × (Fin N → Cell d) → ℝ}
  {H : Fin d → ℝ × (Fin N → Cell d) → ℝ}

theorem KernelSplit.tendsto_particleAction (hk : KernelSplit κ W U K) (hac : RelativeAC μ)
    (a : Fin d) (i : Fin N) (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j)) :
    Tendsto (fun n => pairRow μ i b (regularizedAction κ a n)) atTop (𝓝 (
      (∫ z, b z * particleRow (U a) i z ∂μ) -
      ∑ j, ∫ z, H j z * particleRow (W a j) i z ∂μ)) := by
  have hm (j) := pairRow_tendsto hac i (hH j) (hk.matrix_meas a j)
    (hk.matrix_bound a j) (hk.matrix_zero a j)
  apply ((pairRow_tendsto hac i hb (hk.vector_meas a) (hk.vector_bound a)
    (hk.vector_zero a)).sub (tendsto_finset_sum _ fun j _ => hm j)).congr'
  filter_upwards with n
  simp only [funext (hk.regularized a n)]
  exact (pairRow_parts i hb (smoothSeq_potential (hk.vector_meas a) (hk.vector_per a)
    (hk.vector_bound a) n) (fun j => smoothSeq_potential (hk.matrix_meas a j)
      (hk.matrix_per a j) (hk.matrix_bound a j) n) hw).symm

theorem KernelSplit.tendsto_divAction (hk : KernelSplit κ W U K) (hac : RelativeAC μ)
    (i : Fin N) (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j)) :
    Tendsto (fun n => pairRow μ i b (regularizedAction (kernelDiv κ) () n)) atTop (𝓝 (
      -(∑ j, ∫ z, H j z * particleRow (U j) i z ∂μ))) := by
  have hu (j) := pairRow_tendsto hac i (hH j) (hk.vector_meas j)
    (hk.vector_bound j) (hk.vector_zero j)
  apply (tendsto_finset_sum _ fun j _ => hu j).neg.congr'
  filter_upwards with n
  have hz : PeriodicTest (fun _ : Cell d => (0 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  have hp := pairRow_parts i hb hz (fun j => smoothSeq_potential (hk.vector_meas j)
    (hk.vector_per j) (hk.vector_bound j) n) hw
  simp only [funext (hk.regularized_div n)]
  simpa [pairRow] using hp.symm

theorem KernelSplit.particleAction_eq (hk : KernelSplit κ W U K) (hac : RelativeAC μ)
    (a : Fin d) (i : Fin N) (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j)) :
    particleAction μ κ a i b =
      (∫ z, b z * particleRow (U a) i z ∂μ) -
      ∑ j, ∫ z, H j z * particleRow (W a j) i z ∂μ :=
  (hk.tendsto_particleAction hac a i hb hH hw).limUnder_eq

theorem KernelSplit.divAction_eq (hk : KernelSplit κ W U K) (hac : RelativeAC μ)
    (i : Fin N) (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j)) :
    particleAction μ (kernelDiv κ) () i b =
      -(∑ j, ∫ z, H j z * particleRow (U j) i z ∂μ) :=
  (hk.tendsto_divAction hac i hb hH hw).limUnder_eq

end JabinWang
