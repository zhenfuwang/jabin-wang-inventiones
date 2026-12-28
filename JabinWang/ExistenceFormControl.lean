import JabinWang.Proposition1Existence
import JabinWang.FormEstimate

/-!
# Uniform control of single particle observables by quadratic forms
-/

namespace JabinWang
noncomputable section

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T K C ε : ℝ} {U : Ultrafilter ℕ} {v : Population N d T}
  {q : ℕ → Population N d T} {b g : SpaceTime N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {σ : ℝ}
  {P : Initial N d} {φ : SpaceTime N d → ℝ} {w : Fin N → SpaceTime N d → E}

/-- A bound on each label separately, independent of the observable. -/
def FormControl (v : Population N d T) (K : ℝ) : Prop :=
  ∀ {k : Cell d → ℝ} {C : ℝ}, FormBound k C → Measurable k →
    (∀ a : Fin d → ℤ, Function.Periodic k (fun j => (a j : ℝ))) →
    ∀ i : Fin N, Integrable (fun z => k (z.2 i)) (law v T) ∧
      (∫ z, |k (z.2 i)| ∂law v T) ≤ C * K

/-- The bound is common to all vector fields with divergence f.
Neither the size of a bounded approximation nor its derivatives enter. -/
theorem form_control (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ)
    (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : CompactEntropySolution (density P v) w e F f κ σ T) :
    FormControl v ((T + fisherBudget N P.S κ f σ T / 4) * N) := by
  have h₀ : absoluteKL (base N d) (density P v 0) ≠ ⊤ := by
    rw [density_initial]
    exact P.finite
  obtain ⟨ρ,hv,hρ,_⟩ := h.selection hN hT hσ e hk hd hF h₀
  have hr := hv.initial_absolute.symm.trans_ne h₀
  have ht := right_mem_Icc.mpr hT.le
  have hs : logPairing (base N d) (ρ 0) (ρ 0) = P.S := by
    have h₁ := (absoluteKL_formula (ae_of_all _ (hρ.nonneg 0))
      (hρ.mass 0 (left_mem_Icc.mpr hT.le))).2
    refine h₁.symm.trans ?_
    rw [← hv.initial_absolute,density_initial]
    rfl
  intro k C hb hm hp i
  obtain ⟨hi,hb'⟩ := hρ.form_estimate e hN hσ le_rfl hk hd hF hr ht hb hm hp
  have hl : law v T = particleLaw (base N d) ρ T :=
    (density_law P v T).symm.trans (hv.law le_rfl)
  rw [hl,← hs,← mul_assoc]
  refine ⟨hi i,?_⟩
  refine le_trans ?_ ((div_le_iff₀ (Nat.cast_pos.mpr hN : 0 < (N:ℝ))).mp hb')
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  exact fun j _ => integral_nonneg fun z => abs_nonneg _

end Existence

end

end JabinWang
