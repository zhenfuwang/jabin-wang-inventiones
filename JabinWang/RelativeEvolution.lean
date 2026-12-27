import JabinWang.RelativeRate
import JabinWang.InviscidCanonical
import JabinWang.FluxPaths
import JabinWang.Theorem1Quadratic

/-!
# Recovering the time and spatial balances from the weak reference equation
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc)
open scoped ENNReal Topology RealInnerProductSpace

namespace RelativeFlow

variable {d : ℕ} {c b C G τ σ K L : ℝ} {p q f g A B : Cell d → ℝ}
  {P Q V W : Fin d → Cell d → ℝ}
  {κ : KernelDistribution d} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {u v : ℝ → Cell d → ℝ} {t T M : ℝ}

private theorem canonical_bound (h : Continuous (u t)) {j : Fin d}
    (hw : WeakPartial volume (u t) f (Pi.single j 1))
    (hG : 0 ≤ G) (hb : ∀ᵐ x ∂volume, |f x| ≤ G) :
    ∀ x, |canonicalGrad u t j x| ≤ G := by
  let z := fun x => max (-G) (min G (f x))
  have he : z =ᵐ[volume] f := by
    filter_upwards [hb] with x hx
    simp only [z,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  exact Inviscid.canonicalGrad_bound h (hw.congr (ae_eq_refl _) he) (fun _ =>
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hG) (min_le_left _ _)⟩)

/-- On each good slice the canonical gradient satisfies the same bound
at every point, including exceptional points of the weak derivative. -/
theorem state_of_slice {D : InteractionFields (Cell d) d}
    (hu : TraceReference u T c) (ht : t ∈ Icc 0 T)
    (hs : SpatialSobolev (u t) D M) (he : D.grad = canonicalGrad u t)
    (hb : ∀ᵐ x ∂torusVolume d, |u t x| ≤ G ∧ ∀ j, |D.grad j x| ≤ G) :
    State (u t) (canonicalGrad u t) c G := by
  have hc : Continuous (u t) := hu.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)
  have hper := hu.periodic t ht
  have hv := periodic_ae_of_cell (p := fun y => |y| ≤ G) hper (hb.mono fun _ hx => hx.1)
  have heq : (fun x => max |u t x| G) = fun _ => G :=
    Measure.eq_of_ae_eq (hv.mono fun _ hx => max_eq_right hx)
      (hc.abs.max continuous_const) continuous_const
  have hval (x) : |u t x| ≤ G := max_eq_right_iff.mp (congrFun heq x)
  have hG := (abs_nonneg _).trans (hval 0)
  have hder (j) := canonical_bound hc (hs.weak.1 j) hG
    (periodic_ae_of_cell (p := fun y => |y| ≤ G) (hs.grad j).periodic
      (hb.mono fun _ hx => hx.2 j))
  rw [← he] at hder ⊢
  exact ⟨⟨⟨hper,hs.density.first.1,fun j => (hs.grad j).periodic,
    fun j => (hs.grad j).first.1,fun j =>
      (torusPartial_iff hs.density (hs.grad j)).mpr (hs.weak.1 j)⟩,
    hc,(hu.density t ht).1,fun j => (hs.grad j).measurable,hder⟩,hu.positive,
    hval,(hu.density t ht).2⟩

/-- Data needed to compare two regular solutions. Time derivatives
and the divergence of each flux need only be integrable. -/
structure Evolution (κ : KernelDistribution d) (F : Cell d → E) (f : Cell d → ℝ)
    (e : Fin d → E) (u a : ℝ → Cell d → ℝ) (τ T c C : ℝ) : Prop where
  trace : TraceReference u T c
  time : ReferenceTimeEquation u a T
  integrable : Integrable (Function.uncurry a) ((volume.restrict (Icc 0 T)).prod (torusVolume d))
  local_source : LocallyIntegrable (Function.uncurry a) ((volume.restrict (Icc 0 T)).prod volume)
  spatial : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∃ P : Fin d → Cell d → ℝ,
    State (u s) P c C ∧
    Divergence (torusVelocity κ F u e s) (driftDiv κ f (u s)) ∧
    Divergence (flux (u s) P (torusVelocity κ F u e s) τ) (a s)

/-- Extract all comparison data from the product tests of the torus
equation. The source is the same measurable version used in Theorem 1. -/
theorem of_torus (ht : 0 < T) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hu : TraceReference u T c) (hr : TorusReferenceData u T c)
    (h : TorusFluxEquation κ F u e τ T) :
    ∃ a, Evolution κ F f e u a τ T c (FirstOrder.size u T) := by
  have hsplit := kernelSplit_chosen hk hd
  obtain ⟨_,_,_,hs,_,ha,hl⟩ := h.representative ht hr hsplit he hF
  have hi := integrable_of_integral_eq_one hr.initial
  have ht' := (torusFlux_iff_referenceTime ht.le hsplit hs he hF hr.periodic hi).mp h
  refine ⟨_,hu,ht'.split ht.le hsplit hs,ha,hl,?_⟩
  obtain ⟨_,hM,hz⟩ := hr.slab ht.le h 0 0
  filter_upwards [ae_restrict_mem measurableSet_Icc,hs.spatial,hz.firstOrderSize_bound hM,
    hsplit.source_eq (F := F) (f := f) (e := e) (σ := τ) hs] with s hst hsp hbd heq
  have hstate : State (u s) (canonicalGrad u s) c (FirstOrder.size u T) :=
    state_of_slice hu hst hsp rfl hbd
  obtain ⟨hv,hg,hw⟩ := hsplit.velocity_divergence hsp he hF
  have hdiv : Divergence (torusVelocity κ F u e s) (driftDiv κ f (u s)) := ⟨hv,hg,hw⟩
  refine ⟨_,hstate,hdiv,?_⟩
  rw [heq]
  exact hstate.flux_divergence hdiv (hsplit.source_slice hsp he hF τ).2
    fun _ hφ => hsplit.source_pairing hsp he hF τ hφ

theorem of_reference {r : ℝ → Cell d → ℝ} {S : Set ℝ} (ht : 0 < T)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hp : referenceExponent d ∈ S)
    (hu : QuadraticTheorem1 r u e F f κ T τ c S) :
    ∃ a, Evolution κ F f e u a τ T c (FirstOrder.size r T) := by
  rw [← hu.toReferenceVersion.size]
  have hr := (hu.regularity.data hp).1
  exact of_torus ht he hk hd hF hu.toTraceReference hr (hu.equation.toProducts ht.le hr)

end RelativeFlow

end JabinWang
