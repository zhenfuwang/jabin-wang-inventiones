import JabinWang.AbsolutePotential
import JabinWang.FunctionEstimate

/-!
# Automatic absolute convergence of the particle integrals

When each centered absolute kernel has a bounded divergence potential,
finite Fisher information yields ordinary pair integrals. This includes
the last time, since the closed-interval Fisher bound is already known
for the regularized formulation.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f k D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {σN s t : ℝ} {μ : Measure (ℝ × (Fin N → Cell d))}

/-- Any essentially bounded weight is allowed, including a moving test gradient. -/
theorem PairTests.integrable (h : PairTests μ e) {ι : Type*} {κ : CellAction d ι} {a : ι}
    (hk : KernelDensity κ a k) (hab : AbsolutePotential k) (i : Fin N)
    {b : ℝ × (Fin N → Cell d) → ℝ} (hb : MemLp b ∞ μ) :
    PairIntegrable μ i b k := by
  obtain ⟨hfin, ha, u, hu, hr, _⟩ := h
  intro l hil
  let X := fun z : ℝ × (Fin N → Cell d) => z.2 i - z.2 l
  have hx : Measurable X := by unfold X; fun_prop
  have hH (j) := ((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)
  have hi := hab.integrable hk.measurable hk.integrable hk.periodic hx (ha i l hil)
    hH (hr i l hil)
  exact hi.mul_of_top_right hb

theorem PairTests.interaction_integrable (h : PairTests μ e) (hK : IntegrableKernel K D)
    (ha : ∀ j, AbsolutePotential (K j)) (t : ℝ) : FunctionInteractionIntegrable μ K e t := by
  intro φ hφ _ i j
  obtain ⟨u, _, _, hu⟩ := h.2.2
  exact h.integrable (hK.density j) (ha j) i (((hu φ hφ).1 i).inner_const (𝕜 := ℝ) (e j))

theorem PairTests.divergence_integrable
    (h : PairTests (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) e)
    (hK : IntegrableKernel K D) (ha : AbsolutePotential D) :
    DivergenceIntegrable ρ D s := by
  haveI := h.1
  exact fun i => h.integrable hK.divergence ha i (memLp_const _)

theorem CompactEntropySolution.pairTests_closed
    (e : OrthonormalBasis (Fin d) ℝ E)
    (h : CompactEntropySolution ρ w e F f (functionKernel K) σN t)
    (ht : 0 < t) (hσ : 0 < σN)
    (hk : NegSobolev (functionKernel K)) (hd : NegSobolev (kernelDiv (functionKernel K)))
    (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) (hs : s ∈ Icc 0 t) :
    PairTests (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) e := by
  have hf := fun s hs => (h.limits_closed ht hσ e hk hd hF h0 (s := s) hs).1
  exact h.toProbabilityData.pairTests e.orthonormal h.gradient
    ((ae_restrict_mem measurableSet_Icc).mono hf) hs (hf s hs)

/-- For finite initial entropy this criterion implies equivalence of
the two definitions, without assuming any product integrability. -/
theorem functionEntropySolution_iff_compact
    (ht : 0 < t) (hσ : 0 < σN) (e : OrthonormalBasis (Fin d) ℝ E)
    (hK : IntegrableKernel K D)
    (hk : NegSobolev (functionKernel K)) (hd : NegSobolev (kernelDiv (functionKernel K)))
    (hF : BoundedDivergence F f e)
    (ha : ∀ j, AbsolutePotential (K j)) (ha' : AbsolutePotential D)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    FunctionEntropySolution ρ w e F f K D σN t ↔
      CompactEntropySolution ρ w e F f (functionKernel K) σN t := by
  refine ⟨fun h => h.compact ht hσ e.orthonormal hk hd hK.density hK.divergence h0, fun h => ?_⟩
  have hp := fun s hs => h.pairTests_closed e ht hσ hk hd hF h0 (s := s) hs
  have hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hs => (h.limits_closed ht hσ e hk hd hF h0 hs).1
  have hi := (hp t (right_mem_Icc.mpr ht.le)).interaction_integrable hK ha t
  have hi' := (hp t (right_mem_Icc.mpr ht.le)).divergence_integrable hK ha'
  have heq := (functionParticle_iff_compact h.toProbabilityData ht e.orthonormal h.gradient hf
    hk hK.density).mpr ⟨hi, h.equation⟩
  refine ⟨h.toProbabilityData, heq, h.gradient, h.measurableGradient,
    (ae_restrict_mem measurableSet_Icc).mono fun _ hs => hi'.restrict hs.2, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.dissipation] with s hs hh
  exact ((hp s hs).dissipation_iff hd hK.divergence (hi'.restrict hs.2)).mpr hh

/-- A sufficient condition at the final time involves only the absolute
value of the divergence. The velocity kernel needs no extra potential. -/
theorem FunctionEntropySolution.integrable_closed
    (e : OrthonormalBasis (Fin d) ℝ E) (h : FunctionEntropySolution ρ w e F f K D σN t)
    (ht : 0 < t) (hσ : 0 < σN) (hK : IntegrableKernel K D)
    (hk : NegSobolev (functionKernel K)) (hd : NegSobolev (kernelDiv (functionKernel K)))
    (hF : BoundedDivergence F f e) (ha : AbsolutePotential D)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    DivergenceIntegrable ρ D t := by
  have hc := h.compact ht hσ e.orthonormal hk hd hK.density hK.divergence h0
  exact (hc.pairTests_closed e ht hσ hk hd hF h0 (right_mem_Icc.mpr ht.le)).divergence_integrable
    hK ha

end JabinWang
