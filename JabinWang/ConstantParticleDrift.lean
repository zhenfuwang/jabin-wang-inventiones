import JabinWang.KernelCentering
import JabinWang.DivergenceSize
import JabinWang.InviscidLaw
import JabinWang.MovingRelative

/-!
# The correction for a constant pair velocity when self-interactions are omitted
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

open scoped RealInnerProductSpace
open Finset

theorem add_drift (h : BoundedDivergence F f e) (a : E) :
    BoundedDivergence (fun x => F x + a) f e := by
  refine ⟨h.measurable.add stronglyMeasurable_const,fun b x => congrArg (· + a) (h.periodic b x),
    h.div_measurable,h.div_periodic,h.div_mem,?_⟩
  intro φ hφ
  have hi (j : Fin d) (_ : j ∈ Finset.univ) := (hφ.partial j).integrable.const_mul ⟪a,e j⟫
  have hsum : Integrable (fun x => ∑ j, ⟪a,e j⟫ * cellPartial j φ x) (torusVolume d) :=
    integrable_finset_sum univ hi
  have hf := h.divergence φ hφ
  simp only [inner_add_left,add_mul,sum_add_distrib]
  refine ⟨hf.1.add hsum,?_⟩
  rw [integral_add hf.1 hsum,integral_finset_sum (f := fun j x => ⟪a,e j⟫ * cellPartial j φ x) univ hi]
  simpa only [integral_const_mul,hφ.integral_partial,mul_zero,sum_const_zero,add_zero] using hf.2

/-- Each row contains exactly N − 1 off-diagonal terms and is divided by N.
The drift vanishes for a single particle. -/
noncomputable def driftCorrection (N : ℕ) (e : Fin d → E) (m : Cell d) : E :=
  ∑ j, (((N - 1 : ℕ) : ℝ) / N * m j) • e j

@[simp] theorem driftCorrection_one (e : Fin d → E) (m : Cell d) :
    driftCorrection 1 e m = 0 := by simp [driftCorrection]

variable {μ : Measure (ℝ × (Fin N → Cell d))} {i : Fin N}
  {g : ℝ × (Fin N → Cell d) → ℝ} {k : Cell d → ℝ} {a : ℝ}

theorem restore_row (hg : Integrable g μ) (hk : PairIntegrable μ i g (fun x => k x - a)) :
    PairIntegrable μ i g k ∧
      pairRow μ i g k = pairRow μ i g (fun x => k x - a) +
        ((N - 1 : ℕ) : ℝ) / N * a * (∫ z, g z ∂μ) := by
  have hi (l) (hl : i ≠ l) : Integrable (fun z => g z * k (z.2 i - z.2 l)) μ := by
    simpa only [mul_sub,sub_add_cancel] using (hk l hl).add'' (hg.mul_const a)
  refine ⟨hi,?_⟩
  have he (l) (hl : l ∈ univ.erase i) :
      (∫ z, g z * (k (z.2 i - z.2 l) - a) ∂μ) =
        (∫ z, g z * k (z.2 i - z.2 l) ∂μ) - (∫ z, g z ∂μ) * a := by
    simp_rw [mul_sub]
    rw [integral_sub (hi l (ne_of_mem_erase hl).symm) (hg.mul_const a),integral_mul_const]
  unfold pairRow
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin]
  ring

theorem drift_integral (e : Fin d → E) (m : Cell d)
    {H : Fin N → ℝ × (Fin N → Cell d) → E} (hi : ∀ i, Integrable (H i) μ) :
    Integrable (fun z => ∑ i, ⟪driftCorrection N e m,H i z⟫) μ ∧
    (∫ z, ∑ i, ⟪driftCorrection N e m,H i z⟫ ∂μ) =
      ∑ i, ∑ j, ((N - 1 : ℕ) : ℝ) / N * m j * (∫ z, ⟪H i z,e j⟫ ∂μ) := by
  have hp (i) (j : Fin d) (_ : j ∈ Finset.univ) :=
    ((hi i).const_inner (𝕜 := ℝ) (e j)).const_mul (((N - 1 : ℕ) : ℝ) / N * m j)
  simp only [driftCorrection,sum_inner,real_inner_smul_left]
  have hs (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ∑ j, ((N - 1 : ℕ) : ℝ) / N * m j * ⟪e j,H i z⟫) μ :=
    integrable_finset_sum _ (hp i)
  refine ⟨integrable_finset_sum _ hs,?_⟩
  rw [integral_finset_sum _ hs]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (hp i)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  simp only [real_inner_comm (e j)]

end Inviscid

end JabinWang
