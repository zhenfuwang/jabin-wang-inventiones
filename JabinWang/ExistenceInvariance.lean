import JabinWang.ExistenceRelabel
import JabinWang.ExistenceGradient
import JabinWang.ExistenceDensity
import JabinWang.StrongChaos
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# A weakly closed exchangeability constraint
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

/-- Invariance of the density expressed by bounded linear measurements. -/
def Invariant (v : Population N d T) : Prop :=
  ∀ (e : Perm N) (k : SpaceTime N d → ℝ), MemLp k ∞ (region N d T) →
    (∫ z, v.p z * k z ∂region N d T) -
      (∫ z, v.p z * k ((shuffle d e).symm z) ∂region N d T) = 0

theorem invariant_domain (N d : ℕ) (T : ℝ) :
    Domain (Invariant (N := N) (d := d) (T := T)) :=
  Domain.all fun e => Domain.all fun _ => Domain.imp fun hk =>
    ((Observable.density hk).sub
      (Observable.density (hk.comp_measurePreserving (shuffle_preserves d T e).symm))).zero

variable {v : Population N d T}

theorem permute_integral (v : Population N d T) (e : Perm N) (k : SpaceTime N d → ℝ) :
    (∫ z, v.p (shuffle d e z) * k z ∂region N d T) =
      ∫ z, v.p z * k ((shuffle d e).symm z) ∂region N d T := by
  rw [← (shuffle_preserves d T e).integral_comp' (fun z => v.p z * k ((shuffle d e).symm z))]
  simp only [MeasurableEquiv.symm_apply_apply]

theorem invariant_of_fixed (h : ∀ e : Perm N, ∀ z, v.p (shuffle d e z) = v.p z) :
    Invariant v := by
  intro e k _
  rw [← permute_integral]
  simp only [h, sub_self]

theorem Invariant.ae (h : Invariant v) (e : Perm N) :
    ∀ᵐ z ∂region N d T, v.p (shuffle d e z) = v.p z := by
  have hi : Integrable (fun z => v.p (shuffle d e z)) (region N d T) :=
    (shuffle_preserves d T e).integrable_comp_of_integrable v.mass
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hi.integrableOn) (fun _ _ _ => v.mass.integrableOn)
  intro S hS _
  let k := S.indicator (fun _ => (1 : ℝ))
  have hk : MemLp k ∞ (region N d T) := (memLp_top_const _).indicator hS
  have hf (f : SpaceTime N d → ℝ) :
      (∫ z, f z * k z ∂region N d T) = ∫ z in S, f z ∂region N d T := by
    rw [← integral_indicator hS]
    exact integral_congr_ae (ae_of_all _ fun z => by by_cases hz : z ∈ S <;> simp [k,hz])
  rw [← hf, ← hf, permute_integral]
  exact (sub_eq_zero.mp (h e k hk)).symm

theorem Invariant.exchangeable (h : Invariant v) (P : Initial N d) :
    ExchangeableOn (density P v) T := by
  have he : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ e : Perm N,
      ∀ᵐ x ∂base N d, v.p (s,x ∘ e) = v.p (s,x) :=
    ae_all_iff.mpr fun e => Measure.ae_ae_of_ae_prod (h.ae e)
  unfold ExchangeableOn
  rw [← restrict_Ioc_eq_restrict_Icc]
  filter_upwards [he, ae_restrict_mem measurableSet_Ioc] with s hs hs'
  rw [density_positive_time _ _ hs'.1]
  exact hs

end JabinWang.Existence
