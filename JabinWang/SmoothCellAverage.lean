import JabinWang.TorusMeasure
import JabinWang.CompactAverage

/-!
# Smooth parameter dependence of cell integrals with a fixed L¹ weight
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Cell d → ℝ} {F : H × Cell d → E}

def cellAverage (k : Cell d → ℝ) (F : H × Cell d → E) (x : H) :=
  ∫ y, k y • F (x,y) ∂torusVolume d

def parameterDerivative (F : H × Cell d → E) (z : H × Cell d) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H (Cell d))

private theorem in_closed_cell (d : ℕ) : ∀ᵐ y ∂torusVolume d, y ∈ Icc 0 1 := by
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
    with x hx
  exact ⟨fun j => (hx j (mem_univ j)).1, fun j => (hx j (mem_univ j)).2.le⟩

omit [NormedSpace ℝ H] in
theorem cellAverage_integrable (hk : Integrable k (torusVolume d)) (hf : Continuous F)
    (x : H) : Integrable (fun y => k y • F (x,y)) (torusVolume d) :=
  CompactAverage.average_integrable isCompact_Icc (in_closed_cell d) hk hf x

theorem parameterDerivative_smooth (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (parameterDerivative F) :=
  (hf.fderiv_right (by simp)).clm_comp contDiff_const

variable [ProperSpace H]

theorem hasFDerivAt_cellAverage (hk : Integrable k (torusVolume d))
    (hf : ContDiff ℝ ∞ F) (x : H) :
    HasFDerivAt (cellAverage k F) (cellAverage k (parameterDerivative F) x) x :=
  CompactAverage.hasFDerivAt_average isCompact_Icc (in_closed_cell d) hk hf x

theorem cellAverage_direction (hk : Integrable k (torusVolume d))
    (hf : ContDiff ℝ ∞ F) (x v : H) :
    fderiv ℝ (cellAverage k F) x v =
      ∫ y, k y • fderiv ℝ F (x,y) (v,0) ∂torusVolume d :=
  CompactAverage.average_direction isCompact_Icc (in_closed_cell d) hk hf x v

/-- Smoothness may be iterated without differentiating the integrable weight. -/
theorem cellAverage_smooth (hk : Integrable k (torusVolume d)) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (cellAverage k F) :=
  CompactAverage.average_smooth isCompact_Icc (in_closed_cell d) hk hf

end

end JabinWang
