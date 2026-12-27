import JabinWang.InviscidSelected
import JabinWang.CanonicalDerivatives

/-!
# The canonical gradient of a Lipschitz density

Differentiated spatial averages recover a continuous weak derivative
at every point of a regular slice. At the other times the same
measurable choice is still a bounded weak gradient.
-/

namespace JabinWang.Inviscid
open MeasureTheory Filter
open scoped Topology

variable {d : ℕ} {q B C c : ℝ} {r : ℝ → Cell d → ℝ} {p : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {v : Cell d → ℝ} {j : Fin d}

theorem canonicalGrad_eq (hr : Continuous (r q)) (hv : Continuous v)
    (h : WeakPartial volume (r q) v (Pi.single j 1)) : canonicalGrad r q j = v := by
  funext x
  have he (n) : partialAverage r (Pi.single j 1) n q x = smoothSeq volume v n x :=
    (fderiv_mollify _ hr.locallyIntegrable x _).symm.trans (h.smoothSeq hr.locallyIntegrable n x)
  have ht : Tendsto (fun n => smoothSeq volume v n x) atTop (𝓝 (v x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := volume) (φ := smallBump _) (smallBump_tendsto _) hv x
  unfold canonicalGrad partialVersion
  simp_rw [he]
  exact ht.limsup_eq

theorem canonicalGrad_bound (hr : Continuous (r q))
    (h : WeakPartial volume (r q) v (Pi.single j 1)) (hb : ∀ x, |v x| ≤ C) (x : Cell d) :
    |canonicalGrad r q j x| ≤ C := by
  let u := fun n => partialAverage r (Pi.single j 1) n q x
  have he (n) : u n = smoothSeq volume v n x :=
    (fderiv_mollify _ hr.locallyIntegrable x _).symm.trans (h.smoothSeq hr.locallyIntegrable n x)
  have hu (n) : -C ≤ u n ∧ u n ≤ C := by
    rw [he]
    exact abs_le.mp (smoothSeq_bound (μ := volume) (f := v) (C := C) (fun y => hb y) n x)
  have hl : ∀ᶠ n in atTop, -C ≤ u n := Eventually.of_forall fun n => (hu n).1
  have hh : ∀ᶠ n in atTop, u n ≤ C := Eventually.of_forall fun n => (hu n).2
  refine abs_le.mpr ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le hh) ?_,
    limsup_le_of_le (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le hh⟩
  intro b h
  obtain ⟨_,ha,hb⟩ := (hl.and h).exists
  exact ha.trans hb

theorem RegularSlice.canonical {G : Fin d → Cell d → ℝ}
    (hs : RegularSlice (r q) G c C) (hm : ∀ j, Measurable (canonicalGrad r q j)) :
    RegularSlice (r q) (canonicalGrad r q) c C := by
  have he (j) : canonicalGrad r q j =ᵐ[torusVolume d] G j := by
    have ha := WeakPartial.partialVersion_eq (F := r) (s := q) (hs.weak_cover j)
      hs.continuous.locallyIntegrable (hs.toTorusW11.local_grad j)
    exact ae_restrict_of_ae ha
  have hw (j) : TorusPartial (r q) (canonicalGrad r q j) j := by
    intro ψ hψ
    rw [← hs.weak j ψ hψ]
    exact integral_congr_ae ((he j).mul (ae_eq_refl ψ))
  have hp (j) (b : Fin d → ℤ) :
      Function.Periodic (canonicalGrad r q j) (fun k => (b k : ℝ)) :=
    WeakPartial.partialVersion_periodic (F := r) (s := q) (hs.weak_cover j)
      hs.continuous.locallyIntegrable (hs.periodic_grad j b)
  exact ⟨⟨hs.periodic, hs.integrable, hp, fun j => (hs.integrable_grad j).congr (he j).symm,
    hw⟩, hs.continuous, hs.lower, hm, fun j => canonicalGrad_bound (r := r) (q := q) (j := j)
      hs.continuous (hs.weak_cover j) (hs.bound j)⟩

theorem PositiveReference.canonical (hr : PositiveReference p g c B C) :
    PositiveReference p (canonicalGrad (Function.curry p)) c B C := by
  let r := Function.curry p
  have hm (j) : Measurable (fun z : ℝ × Cell d => canonicalGrad r z.1 j z.2) :=
    canonicalGrad_measurable (r := r) hr.continuous.measurable j
  have hs (q) : RegularSlice (r q) (canonicalGrad r q) c C :=
    RegularSlice.canonical (r := r) (q := q) (hr.slices q) fun j =>
      Measurable.of_uncurry_left (f := fun u => canonicalGrad r u j) (hm j) (x := q)
  exact ⟨⟨hr.continuous, hs, hm, hr.bounded⟩, hr.positive, hr.mass, hr.nonneg⟩

end JabinWang.Inviscid
