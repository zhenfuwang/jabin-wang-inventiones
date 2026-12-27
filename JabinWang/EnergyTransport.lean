import JabinWang.EnergyWork

/-!
# Integration by parts for the transport of a signed density difference
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

open RelativeFlow

variable {d : ℕ} {B C B' C' τ σ L M R : ℝ} {p q f g a : Cell d → ℝ}
  {V W P Q : Fin d → Cell d → ℝ}

/-- One bounded spatial slice. No sign restriction is imposed. -/
structure Slice (p : Cell d → ℝ) (P : Fin d → Cell d → ℝ) (B C : ℝ)
    : Prop extends RegularSlice p P (-B) C where
  upper : ∀ x, |p x| ≤ B

noncomputable def adv (p : Cell d → ℝ) (P V : Fin d → Cell d → ℝ)
    (f : Cell d → ℝ) (x : Cell d) : ℝ :=
  (∑ j, V j x * P j x) + p x * f x

namespace Slice

theorem of_regular {u : ℝ × Cell d → ℝ} {G : ℝ → Fin d → Cell d → ℝ} {c : ℝ}
    (hu : RegularDensity u G c B C) (s : ℝ) : Slice (fun x => u (s,x)) (G s) B C := by
  have h := hu.slices s
  exact ⟨⟨h.toTorusW11,h.continuous,fun x => (abs_le.mp (hu.bounded (s,x))).1,
    h.measurable,h.bound⟩,fun x => hu.bounded (s,x)⟩

theorem value (hp : Slice p P B C) : BoundedObservable p :=
  ⟨hp.continuous.measurable,B,hp.upper⟩

theorem grad (hp : Slice p P B C) (j : Fin d) : BoundedObservable (P j) :=
  ⟨hp.measurable j,C,hp.bound j⟩

theorem test (hp : Slice p P B C) : RelativeFlow.Test p P :=
  RelativeFlow.Test.of_weak hp.value hp.grad hp.periodic hp.weak_cover

theorem sub (hp : Slice p P B C) (hq : Slice q Q B' C') :
    Slice (fun x => p x - q x) (fun j x => P j x - Q j x) (B+B') (C+C') := by
  have hb (x) := (abs_sub _ _).trans (add_le_add (hp.upper x) (hq.upper x))
  have hw (j : Fin d) : TorusPartial (fun x => p x - q x) (fun x => P j x - Q j x) j := by
    intro ψ hψ
    simp only [sub_mul,integral_sub (hψ.integrable_mul_right (hp.integrable_grad j))
      (hψ.integrable_mul_right (hq.integrable_grad j)),
      integral_sub ((hψ.partial j).integrable_mul_right hp.integrable)
        ((hψ.partial j).integrable_mul_right hq.integrable),hp.weak j ψ hψ,hq.weak j ψ hψ]
    ring
  exact ⟨⟨⟨fun k => (hp.periodic k).sub (hq.periodic k), hp.integrable.sub hq.integrable,
    fun j k => (hp.periodic_grad j k).sub (hq.periodic_grad j k),
    fun j => (hp.integrable_grad j).sub (hq.integrable_grad j),hw⟩,
    hp.continuous.sub hq.continuous,fun x => (abs_le.mp (hb x)).1,
    fun j => (hp.measurable j).sub (hq.measurable j),
    fun j x => (abs_sub _ _).trans (add_le_add (hp.bound j x) (hq.bound j x))⟩,hb⟩

theorem adv_integrable (hp : Slice p P B C) (hv : Divergence V f) :
    Integrable (adv p P V f) (torusVolume d) := by
  have hi := integrable_finset_sum univ fun j _ => (hp.grad j).weighted (hv.vector j)
  have hj : Integrable (fun x => p x * f x) (torusVolume d) := by
    simpa only [mul_comm] using hp.value.weighted hv.scalar
  exact hi.add hj

theorem adv_divergence (hp : Slice p P B C) (hv : Divergence V f) :
    Divergence (fun j x => p x * V j x) (adv p P V f) := by
  refine ⟨fun j => ?_,hp.adv_integrable hv,?_⟩
  · simpa only [mul_comm] using hp.value.weighted (hv.vector j)
  intro ψ hψ
  have h := bounded_transport_pairing hp.periodic hp.continuous.measurable hp.measurable
    hp.locally_integrable hp.local_grad hp.weak_cover ((abs_nonneg _).trans (hp.upper 0))
    (abs_nonneg C) (ae_of_all _ hp.upper)
    (fun j => ae_of_all _ fun x => (hp.bound j x).trans (le_abs_self _))
    hv.vector hv.scalar hv.test hψ
  unfold adv
  rw [h,neg_neg]

theorem square_integrable (hp : Slice p P B C) :
    Integrable (fun x => p x ^ 2) (torusVolume d) := by
  simp only [sq]
  exact hp.value.weighted hp.integrable

theorem square_weighted (hp : Slice p P B C) (hf : Integrable f (torusVolume d)) :
    Integrable (fun x => f x * p x ^ 2) (torusVolume d) := by
  simp only [sq]
  exact (hp.value.mul hp.value).weighted hf

/-- Pairing the transport divergence with the signed density removes the
velocity itself. Its divergence is the only remaining coefficient. -/
theorem transport (hp : Slice p P B C) (hv : Divergence V f) :
    2 * (∫ x, adv p P V f x * p x ∂torusVolume d) =
      ∫ x, f x * p x ^ 2 ∂torusVolume d := by
  have ha := hp.adv_divergence hv
  have hi (j) (_ : j ∈ univ) := (hp.grad j).weighted (ha.vector j)
  have he := hp.test.pair ha
  have hpoint (x) : adv p P V f x * p x =
      (∑ j, p x * V j x * P j x) + f x * p x ^ 2 := by
    rw [adv,add_mul,sum_mul]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · ring
  have hj : (∫ x, adv p P V f x * p x ∂torusVolume d) =
      (∑ j, ∫ x, p x * V j x * P j x ∂torusVolume d) +
        ∫ x, f x * p x ^ 2 ∂torusVolume d := by
    simp_rw [hpoint]
    rw [integral_add (integrable_finset_sum _ hi) (hp.square_weighted hv.scalar),
      integral_finset_sum _ hi]
  linarith only [hj,he]

theorem difference (hp : Slice p P B C) (hq : Slice q Q B' C')
    (hv : Divergence V f) (hw : Divergence W g) :
    let δ := fun x => p x - q x
    let U := fun j x => V j x - W j x
    let k := fun x => f x - g x
    2 * (∫ x, (-adv p P V f x - -adv q Q W g x) * δ x ∂torusVolume d) =
      -(∫ x, f x * δ x ^ 2 ∂torusVolume d) -
        2 * ∫ x, adv q Q U k x * δ x ∂torusVolume d := by
  intro δ U k
  let G := fun j x => P j x - Q j x
  have hδ := hp.sub hq
  have hpoint (x) : -adv p P V f x - -adv q Q W g x =
      -(adv δ G V f x + adv q Q U k x) := by
    simp only [adv,δ,G,U,k,mul_sub,sub_mul,sum_sub_distrib]
    ring
  have hi := hδ.value.weighted (hδ.adv_integrable hv)
  have hj := hδ.value.weighted (hq.adv_integrable (hv.sub hw))
  simp_rw [hpoint,neg_mul,add_mul,integral_neg]
  rw [integral_add hi hj]
  linarith only [hδ.transport hv]

end Slice

end FlowEnergy

end JabinWang
