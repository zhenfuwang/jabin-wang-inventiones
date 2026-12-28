import JabinWang.SkewRegularVelocity
import JabinWang.SkewMomentSolution

/-!
# Approximating a distributional external field by ordinary bounded fields
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

variable {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {κ : KernelDistribution d}
    {G : ℕ → Cell d → E} {U : Ultrafilter ℕ} {δ : ℝ}
    {q : ℕ → Population N d T} {B : ℕ → Potential d}
    {ρ : ℝ → Config N d → ℝ} {r : ℕ → ℝ → Config N d → ℝ}
    {w : Fin N → SpaceTime N d → E} {y : ℕ → Fin N → SpaceTime N d → E}

/-- Componentwise boundedness in the approximation gives a bound for
the whole vector, with no requirement that it be uniform in the index. -/
theorem approximation_top (e : OrthonormalBasis (Fin d) ℝ E)
    (h : UniformFormApproximation F f e G) (n : ℕ) : MemLp (G n) ⊤ (torusVolume d) := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hb := ae_all_iff.mpr fun j => cell_linf_bound (h.bounded n j)
  refine memLp_top_of_bound (h.divergence n).measurable.aestronglyMeasurable
    (∑ j, (eLpNorm (fieldComponent (G n) e j) ⊤ (torusVolume d)).toReal) ?_
  filter_upwards [hb] with x hx
  exact (hn _).trans (sum_le_sum fun j _ => hx j)

variable {p : Config N d → ℝ} {D : Cell d → E}

theorem MomentSolution.ordinary (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : MomentSolution A p ρ w e F f κ σ τ T)
    (hu : Represents A D e) (ha : AbsolutePotential (fun x => ‖D x‖)) :
    MomentSolution 0 p ρ w e (F + D) f κ σ τ T :=
  ⟨h.toProposition1Solution.regroup hN hT hτ e hk hd hF (A.diff_zero.symm ▸ hu) ha,h.shifted⟩

theorem MomentSolution.regular (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : MomentSolution A p ρ w e F f κ σ τ T)
    (hu : Represents A D e) (ha : AbsolutePotential (fun x => ‖D x‖))
    (hφ : MovingConfiguration φ) :
    (∫ z, regularParticleTest e F τ φ z ∂particleLaw (base N d) ρ T) + current A w e φ T =
      ∫ z, regularParticleTest e (F + D) τ φ z ∂particleLaw (base N d) ρ T := by
  have hp := h.selected.prepared
  have hi := h.toSolution.auxiliary_current hT hτ e hk hd hF hp.initial
    hu.measurable hu.periodic hu.integrable ha
  have he : Represents (A.diff 0) D e := A.diff_zero.symm ▸ hu
  have ht := (he.regular (hp.gradients le_rfl) hi hφ F τ).2
    ((h.equation_at T ⟨hT.le,le_rfl⟩ φ hφ).2.1)
  simpa only [current,entry_zero,integral_zero,sum_const_zero,add_zero] using ht

/-- In the ordinary equations only the sum of the two external fields
is visible. Its regular action converges to the sum of a regular action
and the distributional current. -/
theorem WeakLimit.regularized (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hg : UniformFormApproximation F f e G)
    (h : WeakLimit U r ρ y w A.mollified A G F e κ τ T)
    (hr : ∀ n, MomentSolution (A.mollified n) p (r n) (y n) e (G n) f κ σ τ T)
    (hφ : MovingConfiguration φ) :
    Tendsto (fun n => ∫ z, regularParticleTest e (G n + A.velocity e n) τ φ z
        ∂particleLaw (base N d) (r n) T) U
      (𝓝 ((∫ z, regularParticleTest e F τ φ z ∂particleLaw (base N d) ρ T) +
        current A w e φ T)) := by
  refine ((h.regular φ hφ).add (h.skew φ hφ)).congr' (Eventually.of_forall fun n => ?_)
  exact (hr n).regular hT hτ e hk hd (hg.divergence n)
    (A.velocity_represents e.orthonormal n) (A.velocity_absolute e n) hφ

end Skew

end

end JabinWang
