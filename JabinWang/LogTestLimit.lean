import JabinWang.SingularMatrix

/-!
# Admissibility of the logarithmic test by approximation

The singular drift acts by the weak divergence of a bounded matrix.
The approximation uses weighted L² convergence of first derivatives and
weighted L¹ convergence of second derivatives. Hölder's inequality handles
the product with the particle score. Convergence of the drift action is
a conclusion of the argument.
-/

namespace JabinWang
open MeasureTheory Finset Filter InteractionFields
open scoped RealInnerProductSpace ENNReal Topology

namespace LpApproximation
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem add_one {g h : ℕ → Ω → ℝ} {a b : Ω → ℝ}
    (hg : LpApproximation μ 1 g a) (hh : LpApproximation μ 1 h b) :
    LpApproximation μ 1 (fun n => g n + h n) (a + b) := by
  refine ⟨fun n => (hg.terms n).add (hh.terms n), hg.limit.add hh.limit, ?_⟩
  have hlim := hg.converges.add hh.converges
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le _) (fun n => ?_)
  rw [add_sub_add_comm]
  exact eLpNorm_add_le ((hg.terms n).sub hg.limit).1 ((hh.terms n).sub hh.limit).1 le_rfl

theorem mul_two {g : ℕ → Ω → ℝ} {a b : Ω → ℝ} (hg : LpApproximation μ 2 g a)
    (hb : MemLp b 2 μ) : LpApproximation μ 1 (fun n => b • g n) (b • a) := by
  refine ⟨fun n => (hg.terms n).smul hb, hg.limit.smul hb, ?_⟩
  have hlim := ENNReal.Tendsto.const_mul hg.converges (Or.inr hb.eLpNorm_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le _) (fun n => ?_)
  rw [← smul_sub]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) ((hg.terms n).sub hg.limit).1 hb.1

theorem component [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ℕ → Ω → E} {a : Ω → E} {e : E} (hg : LpApproximation μ 2 g a) (he : ‖e‖ = 1) :
    LpApproximation μ 2 (fun n z => ⟪g n z, e⟫) (fun z => ⟪a z, e⟫) := by
  refine ⟨fun n => (hg.terms n).inner_const e, hg.limit.inner_const e, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg.converges
    (fun _ => zero_le _) (fun n => eLpNorm_mono fun z => ?_)
  simp only [Pi.sub_apply, ← inner_sub_left]
  simpa only [he, mul_one] using norm_inner_le_norm (𝕜 := ℝ) (g n z - a z) e

end LpApproximation

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {r : ℝ → X → ℝ} {P : ℝ → InteractionFields X d}
  {e : Fin d → E} {u : Fin N → ℝ × (Fin N → X) → E}

/-- The second derivative of the logarithm in the coordinate pair `k`. -/
noncomputable def logHessian (r : ℝ → X → ℝ) (P : ℝ → InteractionFields X d)
    (e : Fin d → E) (i : Fin N) (k : Fin (d * d)) (z : ℝ × (Fin N → X)) : ℝ :=
  let j := finProdFinEquiv.symm k
  (P z.1).hess k (z.2 i) / r z.1 (z.2 i) -
    ⟪referenceScore e r P i z, e j.2⟫ * ((P z.1).grad j.1 (z.2 i) / r z.1 (z.2 i))

/-- Product rule for the derivative of the density times a test gradient,
with the density absorbed into the integration measure. -/
noncomputable def weightedTestDerivative (e : Fin d → E) (u : Fin N → ℝ × (Fin N → X) → E)
    (v : Fin N → ℝ × (Fin N → X) → E)
    (H : Fin N → Fin (d * d) → ℝ × (Fin N → X) → ℝ)
    (i : Fin N) (k : Fin (d * d)) (z : ℝ × (Fin N → X)) : ℝ :=
  let j := finProdFinEquiv.symm k
  ⟪u i z, e j.2⟫ * ⟪v i z, e j.1⟫ + H i k z

variable [MeasurableSpace X] {μ : Measure (ℝ × (Fin N → X))}

theorem weightedTestDerivative_limit {g : ℕ → Fin N → ℝ × (Fin N → X) → E}
    {H : ℕ → Fin N → Fin (d * d) → ℝ × (Fin N → X) → ℝ}
    (he : Orthonormal ℝ e) (hu : ∀ i, MemLp (u i) 2 μ)
    (hg : ∀ i, LpApproximation μ 2 (fun n => g n i) (referenceScore e r P i))
    (hH : ∀ i k, LpApproximation μ 1 (fun n => H n i k) (logHessian r P e i k))
    (i : Fin N) (k : Fin (d * d)) :
    LpApproximation μ 1 (fun n => weightedTestDerivative e u (g n) (H n) i k)
      (weightedLogDerivative r P e u i k) := by
  let j := finProdFinEquiv.symm k
  have ha := (hg i).component (he.norm_eq_one j.1)
  have h := (ha.mul_two ((hu i).inner_const (𝕜 := ℝ) (e j.2))).add_one (hH i k)
  have heq : (fun z => ⟪referenceScore e r P i z, e j.1⟫) =
      (fun z => (P z.1).grad j.1 (z.2 i) / r z.1 (z.2 i)) :=
    funext (referenceScore_component he i j.1)
  rw [heq] at h
  exact h

/-- The bounded potential is paired with the differentiated test. This
also gives integrability of each limiting coefficient. -/
theorem matrixAction_limit {ν : Measure X} {g : ℕ → Fin N → ℝ × (Fin N → X) → E}
    {H : ℕ → Fin N → Fin (d * d) → ℝ × (Fin N → X) → ℝ}
    (he : Orthonormal ℝ e) (hu : ∀ i, MemLp (u i) 2 μ)
    (hV : ∀ (i : Fin N) k, MemLp (matrixFluctuation ν r P i k) ∞ μ)
    (hg : ∀ i, LpApproximation μ 2 (fun n => g n i) (referenceScore e r P i))
    (hH : ∀ i k, LpApproximation μ 1 (fun n => H n i k) (logHessian r P e i k)) :
    Tendsto (fun n => matrixAction μ ν r P (weightedTestDerivative e u (g n) (H n)))
      atTop (𝓝 (matrixAction μ ν r P (weightedLogDerivative r P e u))) ∧
    ∀ i k, Integrable (weightedLogDerivative r P e u i k) μ := by
  have h := weightedTestDerivative_limit (g := g) (H := H) he hu hg hH
  refine ⟨tendsto_finset_sum univ fun i _ => tendsto_finset_sum univ fun k _ => ?_, ?_⟩
  · exact ((h i k).smul_of_bounded (hV i k)).integral
  · exact fun i k => memLp_one_iff_integrable.mp (h i k).limit

end JabinWang
