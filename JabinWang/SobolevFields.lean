import JabinWang.MeasurablePartials
import JabinWang.SobolevEmbedding

/-!
# Choosing gradient and Hessian representatives

Recover the gradient from the density and the Hessian from that gradient,
using only spatial operations. The chosen gradient is clipped at the proven
essential bound. The Hessian may be set to zero outside a measurable set of
good times, since the distributional equations do not see those times.
-/

namespace JabinWang
open MeasureTheory Set Filter

variable {d : ℕ} {r : ℝ → Cell d → ℝ} {P Q : ℝ → InteractionFields (Cell d) d}
  {T M c s : ℝ}

private noncomputable def gradVersion (r : ℝ → Cell d → ℝ) (M : ℝ) (j : Fin d)
    (s : ℝ) (x : Cell d) : ℝ :=
  let G := sobolevGradientBound d M
  max (-G) (min G (partialVersion r (Pi.single j 1) s x))

private theorem gradVersion_bound (r : ℝ → Cell d → ℝ) (M : ℝ) (j : Fin d)
    (s : ℝ) (x : Cell d) : |gradVersion r M j s x| ≤ sobolevGradientBound d M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (sobolevGradientBound_nonneg d M))
    (min_le_left _ _)⟩

private theorem gradVersion_measurable (hr : Measurable (Function.uncurry r)) (M : ℝ)
    (j : Fin d) : Measurable (Function.uncurry (gradVersion r M j)) :=
  measurable_const.max (measurable_const.min (partialVersion_measurable hr _))

private theorem gradVersion_eq (h : SpatialSobolev (r s) (P s) M) (j : Fin d) :
    gradVersion r M j s =ᵐ[volume] (P s).grad j := by
  filter_upwards [(h.weak.1 j).partialVersion_eq h.density.local (h.grad j).local,
    h.gradient j] with x he hb
  rw [Real.norm_eq_abs, abs_le] at hb
  simp only [gradVersion, he, min_eq_right hb.2, max_eq_right hb.1]

private noncomputable def hessVersion (r : ℝ → Cell d → ℝ) (M : ℝ)
    (k : Fin (d * d)) : ℝ → Cell d → ℝ :=
  let j := finProdFinEquiv.symm k
  partialVersion (gradVersion r M j.1) (Pi.single j.2 1)

private theorem hessVersion_spec (h : SpatialSobolev (r s) (P s) M) (k : Fin (d * d)) :
    hessVersion r M k s =ᵐ[volume] (P s).hess k ∧
      ∀ b : Fin d → ℤ, Function.Periodic (hessVersion r M k s) (fun j => (b j : ℝ)) := by
  let j := finProdFinEquiv.symm k
  have he := gradVersion_eq h j.1
  have hw : WeakPartial volume (gradVersion r M j.1 s) ((P s).hess k) (Pi.single j.2 1) :=
    (h.weak.2 k).congr he (ae_eq_refl _)
  have hi : LocallyIntegrable (gradVersion r M j.1 s) volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    exact ((h.grad j.1).local.integrableOn_isCompact hK).congr (ae_restrict_of_ae he.symm)
  exact ⟨hw.partialVersion_eq hi (h.hess k).local,
    fun b => hw.partialVersion_periodic hi ((h.hess k).periodic b)⟩

/-- Jointly measurable fields and their relationship to the original
equivalence classes. The potentials are unchanged even at bad times. -/
structure SobolevFields (P Q : ℝ → InteractionFields (Cell d) d) (T M : ℝ) : Prop where
  vector : ∀ s, (Q s).U = (P s).U
  matrix : ∀ s, (Q s).V = (P s).V
  grad : ∀ j, Measurable (fun z : ℝ × Cell d => (Q z.1).grad j z.2)
  hess : ∀ k, Measurable (fun z : ℝ × Cell d => (Q z.1).hess k z.2)
  periodic : ∀ s ∈ Icc 0 T, ∀ k, ∀ b : Fin d → ℤ, Function.Periodic ((Q s).hess k)
    (fun j => (b j : ℝ))
  gradient_bound : ∀ s, ∀ j x, |(Q s).grad j x| ≤ sobolevGradientBound d M
  grad_eq : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ j, (Q s).grad j =ᵐ[volume] (P s).grad j
  hess_eq : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ k, (Q s).hess k =ᵐ[volume] (P s).hess k
  hessian_bound : ∀ s, HessianL1 (Q s) M

/-- Retain any additional almost-everywhere property of the input slices,
such as Hessian moment bounds or a cancellation against the kernel. -/
theorem SobolevSlab.fields (h : SobolevSlab r P T c M) (hM : 0 ≤ M)
    {p : ℝ → Prop} (hp : ∀ᵐ s ∂volume.restrict (Icc 0 T), p s) :
    ∃ Q, SobolevFields P Q T M ∧
      ∀ s, (p s ∧ ∀ k, (Q s).hess k =ᵐ[volume] (P s).hess k) ∨ (Q s).hess = 0 := by
  classical
  obtain ⟨S, hS, hae, hgood⟩ := goodTimes (h.spatial.and hp)
  let Q : ℝ → InteractionFields (Cell d) d := fun u =>
    { P u with
      grad := fun j => gradVersion r M j u
      hess := fun k x => if u ∈ S then hessVersion r M k u x else 0 }
  have he (u) (hu : u ∈ S) (k) : (Q u).hess k =ᵐ[volume] (P u).hess k := by
    simpa only [Q, if_pos hu] using (hessVersion_spec (hgood u hu).1 k).1
  have hz (u) (hu : u ∉ S) : (Q u).hess = 0 := by
    funext k x
    exact if_neg hu
  refine ⟨Q, ⟨fun _ => rfl, fun _ => rfl, gradVersion_measurable h.measurable M,
    ?_, ?_, fun u j x => gradVersion_bound r M j u x,
    h.spatial.mono (fun _ hs => gradVersion_eq hs), hae.mono he, ?_⟩, ?_⟩
  · intro k
    have hm : Measurable (Function.uncurry (hessVersion r M k)) :=
      partialVersion_measurable (gradVersion_measurable h.measurable M _) _
    exact hm.ite (measurable_fst hS) measurable_const
  · intro u _ k b x
    by_cases hu : u ∈ S
    · simpa only [Q, if_pos hu] using (hessVersion_spec (hgood u hu).1 k).2 b x
    · rw [hz u hu]
      rfl
  · intro u k
    by_cases hu : u ∈ S
    · have heq : (Q u).hess k =ᵐ[torusVolume d] (P u).hess k := ae_restrict_of_ae (he u hu k)
      obtain ⟨hi, hb⟩ := ((hgood u hu).1.hess k).first
      exact ⟨hi.congr heq.symm, (integral_congr_ae (heq.fun_comp (fun x => ‖x‖))).trans_le hb⟩
    · rw [hz u hu]
      exact ⟨integrable_zero _ _ _, by simpa using hM⟩
  · intro u
    by_cases hu : u ∈ S
    · exact Or.inl ⟨(hgood u hu).2, he u hu⟩
    · exact Or.inr (hz u hu)

end JabinWang
