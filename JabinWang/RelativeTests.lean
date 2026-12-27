import JabinWang.RelativeSlice
import JabinWang.TransportProduct

/-!
# Periodic first-order tests for integrable divergences
-/

namespace JabinWang
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology

namespace RelativeFlow

variable {d : ℕ} {c b C G : ℝ} {p q f g : Cell d → ℝ}
  {P Q V W : Fin d → Cell d → ℝ}

/-- Both the field and its divergence are in L¹ on the cell. -/
structure Divergence (V : Fin d → Cell d → ℝ) (f : Cell d → ℝ) : Prop where
  vector : ∀ j, Integrable (V j) (torusVolume d)
  scalar : Integrable f (torusVolume d)
  test : ∀ φ, PeriodicTest φ → (∫ x, f x * φ x ∂torusVolume d) =
    -(∑ j, ∫ x, V j x * cellPartial j φ x ∂torusVolume d)

/-- A test and gradient for which the divergence pairing extends. -/
structure Test (p : Cell d → ℝ) (P : Fin d → Cell d → ℝ) : Prop where
  value : BoundedObservable p
  grad : ∀ j, BoundedObservable (P j)
  pair : ∀ {V : Fin d → Cell d → ℝ} {f : Cell d → ℝ}, Divergence V f →
    (∫ x, f x * p x ∂torusVolume d) = -(∑ j, ∫ x, V j x * P j x ∂torusVolume d)

theorem Divergence.sub (hv : Divergence V f) (hw : Divergence W g) :
    Divergence (fun j x => V j x - W j x) (fun x => f x - g x) := by
  refine ⟨fun j => (hv.vector j).sub (hw.vector j), hv.scalar.sub hw.scalar, ?_⟩
  intro φ hφ
  have hvec (j : Fin d) := integral_sub ((hφ.partial j).integrable_mul_right (hv.vector j))
    ((hφ.partial j).integrable_mul_right (hw.vector j))
  simp only [sub_mul, integral_sub (hφ.integrable_mul_right hv.scalar)
    (hφ.integrable_mul_right hw.scalar), hvec, hv.test φ hφ, hw.test φ hφ, sum_sub_distrib]
  ring

theorem Test.sub (hp : Test p P) (hq : Test q Q) :
    Test (fun x => p x - q x) (fun j x => P j x - Q j x) := by
  refine ⟨hp.value.sub hq.value,fun j => (hp.grad j).sub (hq.grad j),?_⟩
  intro V f hv
  have hvec (j : Fin d) := integral_sub ((hp.grad j).weighted (hv.vector j))
    ((hq.grad j).weighted (hv.vector j))
  simp only [mul_sub,integral_sub (hp.value.weighted hv.scalar) (hq.value.weighted hv.scalar),
    hvec,hp.pair hv,hq.pair hv,sum_sub_distrib]
  ring

theorem Test.constant : Test (fun _ : Cell d => 1) (fun _ _ => 0) := by
  refine ⟨BoundedObservable.constant 1,fun _ => BoundedObservable.constant 0,?_⟩
  intro V f hv
  simpa [cellPartial] using hv.test (fun _ => 1) ⟨contDiff_const,fun _ _ => rfl⟩

private theorem local_obs (hp : BoundedObservable p) : LocallyIntegrable p volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  haveI : IsFiniteMeasure ((volume : Measure (Cell d)).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact hp.integrable _

theorem Test.of_weak (hp : BoundedObservable p) (hP : ∀ j, BoundedObservable (P j))
    (hper : ∀ k : Fin d → ℤ, Function.Periodic p (fun j => (k j : ℝ)))
    (hw : ∀ j, WeakPartial volume p (P j) (Pi.single j 1)) :
    Test p P := by
  obtain ⟨B,hB⟩ := hp.bounded
  choose A hA using fun j => (hP j).bounded
  have ha (j : Fin d) := (abs_nonneg _).trans (hA j 0)
  have hsum := Finset.sum_nonneg (s := univ) fun i _ => ha i
  refine ⟨hp,hP,?_⟩
  intro V f hv
  have he := bounded_transport_pairing hper hp.measurable (fun j => (hP j).measurable)
    (local_obs hp) (fun j => local_obs (hP j)) hw ((abs_nonneg _).trans (hB 0)) hsum
    (ae_of_all _ hB) (fun j => ae_of_all _ fun x => (hA j x).trans
      (single_le_sum (fun i _ => ha i) (mem_univ j))) hv.vector hv.scalar hv.test
    (ψ := fun _ => 1) ⟨contDiff_const,fun _ _ => rfl⟩
  have hi (j) (_ : j ∈ Finset.univ) := (hP j).weighted (hv.vector j)
  simp [cellPartial,mul_comm (p _) (f _)] at he
  rw [integral_add (integrable_finset_sum _ hi) (hp.weighted hv.scalar),
    integral_finset_sum _ hi] at he
  linarith only [he]

namespace State

theorem test (hp : State p P c C) : Test p P :=
  Test.of_weak hp.value hp.grad hp.periodic hp.weak_cover

theorem log_test (hp : State p P c C) :
    Test (fun x => log (p x)) (score p P) := by
  refine Test.of_weak ⟨hp.continuous.measurable.log,hp.logDensity.log_bound⟩ hp.score_obs
    (fun k x => congrArg Real.log (hp.periodic k x)) ?_
  intro j
  exact (hp.weak_cover j).log hp.continuous (hp.local_grad j) hp.positive hp.lower
    (fun x => (le_abs_self _).trans (hp.upper x))

theorem log_ratio_test (hp : State p P c C) (hq : State q Q b G) :
    Test (fun x => log (p x / q x)) (gap p q P Q) := by
  have he (x) := Real.log_div (hp.pos x).ne' (hq.pos x).ne'
  simp_rw [he]
  exact hp.log_test.sub hq.log_test

theorem quotient_test (hp : State p P c C) (hq : State q Q b G) :
    Test (fun x => p x / q x) (fun j x =>
      P j x / q x - score q Q j x * (p x / q x)) := by
  have ht := hp.value.div hq.value hq.positive hq.lower
  refine Test.of_weak ht (fun j => ((hp.grad j).div hq.value hq.positive hq.lower).sub
    ((hq.score_obs j).mul ht)) ?_ ?_
  · intro k x
    simp only [hp.periodic k x,hq.periodic k x]
  · intro j
    exact (hp.weak_cover j).div (hq.weak_cover j) hq.continuous (hq.local_grad j)
      hp.continuous.locallyIntegrable (hp.local_grad j) hq.positive hq.lower (hq.bound j)

theorem complement_test (hp : State p P c C) (hq : State q Q b G) :
    Test (fun x => 1 - p x / q x) (fun j x =>
      -(p x / q x * gap p q P Q j x)) := by
  have he (j x) : -(p x / q x * gap p q P Q j x) =
      0 - (P j x / q x - score q Q j x * (p x / q x)) := by
    have h := (hp.pos x).ne'
    have h' := (hq.pos x).ne'
    unfold gap score
    field_simp
    ring
  simp_rw [he]
  exact Test.constant.sub (hp.quotient_test hq)

end State

end RelativeFlow

end JabinWang
