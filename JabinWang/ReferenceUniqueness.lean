import JabinWang.ParticleStability
import JabinWang.KernelRepresentative

/-!
# Identifying continuous solutions from zero relative entropy
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

/-- For continuous periodic representatives the zero set of relative
entropy is the pointwise diagonal, including outside the chosen cell. -/
theorem TraceReference.kl_zero_iff (hu : TraceReference u T c) (hv : TraceReference v T b)
    (ht : t ∈ Icc 0 T) :
    densityKL (torusVolume d) (u t) (v t) = 0 ↔ u t = v t := by
  have hc : Continuous (u t) :=
    hu.continuous.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)
  have hb : Continuous (v t) :=
    hv.continuous.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)
  rw [densityKL_eq_zero_iff (ae_of_all _ fun x => (hu.pos ht x).le)
    (ae_of_all _ fun x => (hv.pos ht x).le) (hu.density t ht).2 (hv.density t ht).2]
  exact ⟨fun he => (Continuous.ae_eq_iff_eq volume hc hb).mp
    (Inviscid.periodic_ae_eq (hu.periodic t ht) (hv.periodic t ht) he),
    fun he => EventuallyEq.of_eq he⟩

theorem ReferenceVersion.initial_distance (hu : ReferenceVersion r u T c)
    (hv : ReferenceVersion s v T b) :
    densityKL (torusVolume d) (u 0) (v 0) = densityKL (torusVolume d) (r 0) (s 0) :=
  densityKL_congr (ae_restrict_of_ae hu.initial) (ae_restrict_of_ae hv.initial)

theorem ReferenceVersion.initial_zero (hu : ReferenceVersion r u T c)
    (hv : ReferenceVersion s v T b) (hT : 0 ≤ T) (h0 : r 0 =ᵐ[torusVolume d] s 0) :
    densityKL (torusVolume d) (r 0) (s 0) = 0 := by
  rw [← hu.initial_distance hv, densityKL_congr
    ((show u 0 =ᵐ[torusVolume d] r 0 from ae_restrict_of_ae hu.initial).trans
    (h0.trans (ae_restrict_of_ae hv.initial.symm))) (ae_eq_refl _)]
  exact (hv.kl_zero_iff hv.toTraceReference (left_mem_Icc.mpr hT)).mpr rfl

theorem ReferenceVersion.raw_eq (hu : ReferenceVersion r u T c)
    (hv : ReferenceVersion s v T b) (he : EqOn u v (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] s t := by
  filter_upwards [hu.agree, hv.agree, ae_restrict_mem measurableSet_Icc] with t hr hs ht
  exact hr.symm.trans ((EventuallyEq.of_eq (he ht)).trans hs)

theorem ReferenceVersion.uniqueness_of_bound (hu : ReferenceVersion r u T c)
    (hv : ReferenceVersion s v T b) (hT : 0 ≤ T) (h0 : r 0 =ᵐ[torusVolume d] s 0)
    (h : ∀ t ∈ Icc 0 T, densityKL (torusVolume d) (u t) (v t) ≤
      stabilityBound κ τ τ b (FirstOrder.size s T) t (densityKL (torusVolume d) (r 0) (s 0))) :
    EqOn u v (Icc 0 T) := by
  intro t ht
  have hb := h t ht
  rw [hu.initial_zero hv hT h0, stabilityBound_self] at hb
  exact (hu.kl_zero_iff hv.toTraceReference ht).mp (le_antisymm hb (zero_le _))

/-- Equality of initial laws and diffusivities forces equality of the
reference solutions. The common particle family need not be exchangeable. -/
theorem QuadraticTheorem1.uniqueness_of_particles
    (hu : QuadraticTheorem1 r u e F f κ T τ c P)
    (hv : QuadraticTheorem1 s v e F f κ T τ b Q)
    (hT : 0 < T) (hτ : 0 < τ) (hinit : r 0 =ᵐ[torusVolume d] s 0)
    (hp : ∀ N, 0 < N → 0 < ν N) (hν : Tendsto ν atTop (𝓝 τ))
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (ν N) T)
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    EqOn u v (Icc 0 T) :=
  hu.toReferenceVersion.uniqueness_of_bound hv.toReferenceVersion hT.le hinit
    (hu.stability_of_particles hv hT hτ hp hν hsol h0)

end JabinWang
