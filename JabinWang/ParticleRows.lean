import JabinWang.SingularEntropySolution
import JabinWang.SingularReference

/-!
# Empirical rows and their averages under the reference density

For a bounded potential evaluated at relative positions, the empirical
row and its convolution are bounded under any law supported on Sobolev
slices. This applies to an individual time slice and to a time integral.
-/

namespace JabinWang
open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {μ : Measure (ℝ × (Fin N → Cell d))}
  {k : Cell d → ℝ} {r : ℝ → Cell d → ℝ} {M K : ℝ}

/-- The empirical potential before subtracting the mean field. -/
noncomputable def particleRow (k : Cell d → ℝ) (i : Fin N) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  empiricalRowMean (fun x y => k (x - y)) i z.2

/-- Convolution in the relative position variable, evaluated at particle i. -/
noncomputable def particleConv (k : Cell d → ℝ) (r : ℝ → Cell d → ℝ)
    (i : Fin N) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  ∫ y, k y * r z.1 (z.2 i - y) ∂torusVolume d

theorem particleRow_memLp (hm : Measurable k) (hb : ∀ x, |k x| ≤ K) (i : Fin N) :
    MemLp (particleRow k i) ∞ μ := by
  have hmeas : Measurable (particleRow k i) := by
    unfold particleRow empiricalRowMean
    exact (Finset.measurable_sum univ fun j _ => hm.comp
      (((measurable_pi_apply i).comp measurable_snd).sub
        ((measurable_pi_apply j).comp measurable_snd))).div_const _
  refine memLp_top_of_bound hmeas.aestronglyMeasurable K (ae_of_all _ fun z => ?_)
  have hn := (Nat.cast_pos (α := ℝ)).mpr i.pos
  rw [particleRow, empiricalRowMean, Real.norm_eq_abs, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hb _).trans_eq
    (by simp [mul_comm]))

theorem particleConv_memLp (hm : Measurable k)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ)))
    (hb : ∀ x, |k x| ≤ K) (hr : Measurable (Function.uncurry r))
    (hs : ∀ᵐ z ∂μ, CellLp (r z.1) M) (i : Fin N) :
    MemLp (particleConv k r i) ∞ μ := by
  have hmeas : Measurable (fun z : (ℝ × (Fin N → Cell d)) × Cell d =>
      (z.1.1, z.1.2 i - z.2)) := by fun_prop
  have h : Measurable (particleConv k r i) :=
    ((hm.comp measurable_snd).mul (hr.comp hmeas)).stronglyMeasurable.integral_prod_right'.measurable
  refine memLp_top_of_bound h.aestronglyMeasurable (K * M) ?_
  filter_upwards [hs] with z hz
  exact hz.convolution_bound hp hb _

/-- The density is nonnegative only almost everywhere. Taking its positive
part before reflection leaves both integrals unchanged. -/
theorem particleConv_eq (hk : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ)))
    (i : Fin N) (z : ℝ × (Fin N → Cell d)) (hr : CellLp (r z.1) M)
    (hpos : ∀ᵐ y ∂volume, 0 ≤ r z.1 y) :
    (∫ y, k (z.2 i - y) ∂referenceLaw (torusVolume d) r z.1) = particleConv k r i z := by
  let p := fun x => max (r z.1 x) 0
  have hp : ∀ b : Fin d → ℤ, Function.Periodic p (fun j => (b j : ℝ)) :=
    fun b x => congrArg (fun a => max a 0) (hr.periodic b x)
  have he : referenceLaw (torusVolume d) r z.1 =
      (torusVolume d).withDensity (fun y => ENNReal.ofReal (p y)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_of_ae hpos] with y hy
    simp [p, hy]
  rw [he, integral_reference_sub hk hp (fun _ => le_max_right _ _) (hr.measurable.max
    measurable_const)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    ((Measure.measurePreserving_sub_left volume (z.2 i)).quasiMeasurePreserving.ae hpos)]
    with y hy
  exact congrArg (k y * ·) (max_eq_left hy)

theorem integrable_inner_of_top {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : Measure Ω} {f g : Ω → E}
    (hf : Integrable f m) (hg : MemLp g ∞ m) : Integrable (fun z => ⟪f z, g z⟫) m := by
  refine (hf.norm.mul_of_top_left hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  exact ae_of_all _ fun _ => norm_inner_le_norm _ _

end JabinWang
