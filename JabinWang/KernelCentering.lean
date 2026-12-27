import JabinWang.EssentialKernel
import JabinWang.BoundedKernel
import JabinWang.Theorem1Lorentz

/-!
# Removing a constant velocity in the two kernel classes of Theorem 2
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

/-- Removing any constant vector preserves the distributional divergence. -/
noncomputable def subtractVelocity (K : Fin d → Cell d → ℝ) (m : Cell d) :=
  fun j x => K j x - m j

theorem subtract_integrable (h : IntegrableKernel K D) (m : Cell d) :
    IntegrableKernel (subtractVelocity K m) D := by
  refine ⟨fun j => (h.measurable j).sub_const _,fun j a x => ?_,
    fun j => (h.integrable j).sub (integrable_const _),h.divergence.measurable,
    h.divergence.periodic,h.divergence.integrable,?_⟩
  · exact congrArg (· - m j) (h.periodic j a x)
  intro φ hφ
  rw [← h.divergence.action _ hφ]
  unfold kernelDiv functionKernel subtractVelocity
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [sub_mul]
  rw [integral_sub ((hφ.partial j).integrable_mul_right (h.integrable j))
      ((hφ.partial j).integrable.const_mul _),integral_const_mul,hφ.integral_partial,mul_zero,sub_zero]

theorem absolutePotential_ae (hd : 0 < d) (hA : 0 ≤ A) (hm : Measurable D)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic D (fun j => (a j : ℝ)))
    (hb : ∀ᵐ x ∂torusVolume d, |D x| ≤ A) : AbsolutePotential D := by
  obtain ⟨g,hg,hg'⟩ := bounded_representative hd hA hm hp hb
  obtain ⟨c,V,hV,ht⟩ := absolutePotential_of_bounded hg.measurable hg.periodic hg'
  refine ⟨c,V,hV,fun φ hφ => ?_⟩
  rw [← ht φ hφ]
  have he : D =ᵐ[torusVolume d] g := ae_restrict_of_ae hg.agree
  exact integral_congr_ae ((he.fun_comp abs).mul (ae_eq_refl φ))

/-- A bounded divergence automatically has zero mean and a bounded
periodic primitive, also in dimension one. -/
theorem div_mem (h : IntegrableKernel K D) (hd : 0 < d) (hL : 0 ≤ L)
    (hb : ∀ᵐ x ∂torusVolume d, |D x| ≤ L) : NegSobolev (kernelDiv (functionKernel K)) := by
  obtain ⟨g,hg,hg'⟩ := bounded_representative hd hL h.divergence.measurable
    h.divergence.periodic hb
  have he : D =ᵐ[torusVolume d] g := ae_restrict_of_ae hg.agree
  have hz : (∫ x, g x ∂torusVolume d) = 0 := by
    rw [← integral_congr_ae he]
    have hi := h.divergence.action (fun _ => 1) ⟨contDiff_const,fun _ _ => rfl⟩
    simpa [kernelDiv,functionKernel,cellPartial] using hi.symm
  obtain ⟨V,hm,hp,hv,ht⟩ := exists_periodic_primitive hL hg.measurable hg.periodic hg' hz
  refine ⟨L,hL,fun _ => V,?_,fun _ j => ⟨hm j,hp j,ae_of_all _ (hv j)⟩⟩
  intro i φ hφ
  cases i
  exact (h.divergence.action φ hφ).trans
    ((integral_congr_ae (he.mul (ae_eq_refl φ))).trans (ht φ hφ))

theorem EssentialKernel.odd_mean (h : EssentialKernel K D A L) (ho : EssentialOdd K A)
    (j : Fin d) : (∫ x, K j x ∂torusVolume d) = 0 := by
  have he := integral_cell_sub (h.periodic j) 0
  simp only [zero_sub] at he
  rw [integral_congr_ae (ho.2 j).2,integral_neg] at he
  linarith

theorem EssentialKernel.center_bounded (h : EssentialKernel K D A L) (hd : 0 < d)
    (hb : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A) :
    ∃ m : Cell d, NegSobolev (functionKernel (subtractVelocity K m)) ∧
      ∀ j, AbsolutePotential (subtractVelocity K m j) := by
  let m : Cell d := fun j => ∫ x, K j x ∂torusVolume d
  let J := subtractVelocity K m
  have hi := subtract_integrable (h.integrable hd) m
  have ha := h.nonneg
  have hm (j) : |m j| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae ((h.integrable hd).integrable j).norm
        (integrable_const A) (hb j)).trans_eq (by simp))
  have hj (j) : ∀ᵐ x ∂torusVolume d, |J j x| ≤ A + A :=
    (hb j).mono fun x hx => (abs_sub _ _).trans (add_le_add hx (hm j))
  have hn : 0 ≤ A + A := add_nonneg ha ha
  choose g hg hg' using fun j => bounded_representative hd hn (hi.measurable j) (hi.periodic j) (hj j)
  have hzero (j) : (∫ x, g j x ∂torusVolume d) = 0 := by
    rw [← integral_congr_ae (show J j =ᵐ[torusVolume d] g j from ae_restrict_of_ae (hg j).agree)]
    unfold J subtractVelocity
    rw [integral_sub ((h.integrable hd).integrable j) (integrable_const _)]
    simp [m]
  refine ⟨m,?_,fun j => absolutePotential_ae hd hn (hi.measurable j) (hi.periodic j) (hj j)⟩
  rw [functionKernel_congr fun j => (hg j).agree]
  exact functionKernel_mem (fun j => (hg j).measurable) (fun j => (hg j).periodic) hn hg' hzero

/-- Both classes in Theorem 2 reduce to the potential assumptions in
Proposition 1 after subtraction of a constant. Odd kernels already have
zero mean, so their velocity is unchanged. -/
theorem EssentialKernel.center (h : EssentialKernel K D A L) (hd : 0 < d) :
    ∃ m : Cell d, IntegrableKernel (subtractVelocity K m) D ∧
      NegSobolev (functionKernel (subtractVelocity K m)) ∧
      NegSobolev (kernelDiv (functionKernel (subtractVelocity K m))) ∧
      (∀ j, AbsolutePotential (subtractVelocity K m j)) ∧ AbsolutePotential D := by
  have hc : ∃ m : Cell d, NegSobolev (functionKernel (subtractVelocity K m)) ∧
      ∀ j, AbsolutePotential (subtractVelocity K m j) := by
    rcases h.velocity with hb | ho
    · exact h.center_bounded hd hb
    have ha := h.nonneg
    have hv (j) := LorentzBound.of_inverseDistance (show 0 < A + 1 by positivity)
      (h.measurable j) ((ho.2 j).1.mono fun _ hx => hx.trans (le_add_of_nonneg_right zero_le_one))
    refine ⟨0,?_⟩
    have hz : subtractVelocity K 0 = K := by ext j x; simp [subtractVelocity]
    rw [hz]
    exact ⟨proposition2 ho.1 hv (h.odd_mean ho),fun j => (hv j).absolutePotential ho.1⟩
  obtain ⟨m,hm,hv⟩ := hc
  have hi := subtract_integrable (h.integrable hd) m
  exact ⟨m,hi,hm,div_mem hi hd h.div_nonneg h.bound,hv,
    absolutePotential_ae hd h.div_nonneg h.div_measurable h.div_periodic h.bound⟩

end Inviscid

end JabinWang
