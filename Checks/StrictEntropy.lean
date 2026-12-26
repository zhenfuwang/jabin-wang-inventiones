import Checks.StationaryDensity
import JabinWang.ParticleKL

/-!
# Strict entropy and Fisher information of nonuniform equilibria

A continuous periodic function equal to a constant almost everywhere
on the probability cell is equal to it on the entire cover. Thus a
single nonzero derivative rules out both zero entropy relative to the
uniform law and zero cumulative Fisher information at positive times.
-/

namespace JabinWang.Checks
open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : (Fin N → Cell d) → ℝ} {e : Fin d → E} {s c : ℝ}
  {i : Fin N} {j : Fin d} {x : Fin N → Cell d}

theorem joint_eq_const (hp : JointPeriodicTest p)
    (ha : ∀ᵐ y ∂Measure.pi (fun _ => torusVolume d), p y = c) : p = fun _ => c := by
  let S : Set (Cell d) := Set.univ.pi fun _ => Ico (0 : ℝ) 1
  have he : Measure.pi (fun _ : Fin N => torusVolume d) =
      volume.restrict (Set.univ.pi fun _ : Fin N => S) :=
    (Measure.restrict_pi_pi (fun _ : Fin N => (volume : Measure (Cell d))) (fun _ => S)).symm
  rw [he] at ha
  let a := fun b : Fin N → Fin d → ℤ => fun i j => (b i j : ℝ)
  have hall : ∀ᵐ y ∂volume, ∀ b : Fin N → Fin d → ℤ,
      y - a b ∈ Set.univ.pi (fun _ => S) → p (y - a b) = c :=
    ae_all_iff.mpr fun b => (measurePreserving_sub_right volume (a b)).quasiMeasurePreserving.ae
      (ae_imp_of_ae_restrict ha)
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hp.1.continuous continuous_const
  filter_upwards [hall] with y hy
  let b := fun i j => ⌊y i j⌋
  exact ((hp.2.1 b).sub_eq y).symm.trans
    (hy b fun _ _ _ _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)

namespace StationaryDensity

theorem strict_kl (h : StationaryDensity p) (hx : jointPartial i j p x ≠ 0) :
    0 < particleKL (torusVolume d) p (fun _ => 1) := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have ha := (particleKL_eq_zero_iff (ae_of_all _ fun y => (h.positive y).le)
    h.mass (ae_of_all _ fun _ => zero_le_one) (by simp)).mp hz
  have he : p = fun _ => 1 := joint_eq_const h.test (ha.mono fun _ hy => by simpa [productDensity] using hy)
  apply hx
  simp [he, jointPartial]

theorem strict_fisher (h : StationaryDensity p) (hx : jointPartial i j p x ≠ 0)
    (he : Orthonormal ℝ e) (hs : 0 < s) :
    0 < scoreEnergy (particleLaw (Measure.pi fun _ => torusVolume d) (fun _ => p) s)
      (densityScore (fun _ => p) (configurationTest e p).grad) := by
  have ht := h.testing he s
  rw [scoreEnergy_densityScore ht.measurable ht.nonneg]
  have hi := (h.fisher e s).fisher i
  have hn (k : Fin N) (z : ℝ × (Fin N → Cell d)) :
      0 ≤ ‖(configurationTest e p).grad k z‖ ^ 2 / p z.2 :=
    div_nonneg (sq_nonneg _) (h.positive _).le
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => integral_nonneg (hn k))
    (Finset.mem_univ i))
  refine lt_of_le_of_ne (integral_nonneg (hn i)) fun hz => ?_
  have ha := (integral_eq_zero_iff_of_nonneg (hn i) hi).mp hz.symm
  haveI : NeZero (volume.restrict (Ioc 0 s)) :=
    ⟨by simp [Measure.restrict_eq_zero, Real.volume_Ioc, hs]⟩
  obtain ⟨q, hq⟩ := (Measure.ae_ae_of_ae_prod ha).exists
  have heq : jointPartial i j p = fun _ => 0 := by
    apply joint_eq_const (partial_joint h.test i j)
    filter_upwards [hq] with y hy
    have hv : (configurationTest e p).grad i (q, y) = 0 := by
      simpa [div_eq_zero_iff, (h.positive y).ne'] using hy
    rw [← configuration_coordinate he p i j (q, y), hv, inner_zero_left]
  exact hx (congrFun heq x)

end StationaryDensity
end JabinWang.Checks
