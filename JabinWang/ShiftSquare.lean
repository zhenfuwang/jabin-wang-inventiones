import JabinWang.SquareApproximation
import JabinWang.TimeAverageMoment

/-!
# Second moments uniform under translations

Spatial, space-time and forward time mollifications are all averages of
translations. The observation measure need not be translation invariant.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {G Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Ω → G} {f : G → ℝ} {C : ℝ}

/-- A single second moment bound for all translates at the observed points. -/
def ShiftSquare (μ : Measure Ω) (X : Ω → G) (f : G → ℝ) (C : ℝ) : Prop :=
  ∀ y : G, SquareBound μ (fun z => f (X z + y)) C

omit [IsFiniteMeasure μ] [MeasurableSpace G] [BorelSpace G] in
theorem ShiftSquare.zero (h : ShiftSquare μ X f C) :
    SquareBound μ (fun z => f (X z)) C := by simpa using h 0

theorem ShiftSquare.smooth [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {m : Measure G} [m.IsAddHaarMeasure] (h : ShiftSquare μ X f C) (hX : Measurable X)
    (hf : Measurable f) (n : ℕ) : ShiftSquare μ X (smoothSeq m f n) C := by
  intro a
  let φ := smallBump G n
  apply SquareBound.average (ν := m) (F := fun z y => f (X z + a - y))
    φ.nonneg_normed φ.continuous_normed.measurable φ.integrable_normed φ.integral_normed
  · exact hf.comp (((hX.comp measurable_fst).add_const a).sub measurable_snd)
  · exact ae_of_all _ fun y => by simpa only [← add_sub_assoc] using h (a - y)

/-- Strong convergence in the observed measure for ordinary mollification. -/
theorem ShiftSquare.smooth_limit [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {m : Measure G} [m.IsAddHaarMeasure] (h : ShiftSquare μ X f C) (hX : Measurable X)
    (hac : ∀ {p : G → Prop}, (∀ᵐ x ∂m, p x) → ∀ᵐ z ∂μ, p (X z))
    (hf : Measurable f) (hl : LocallyIntegrable f m) :
    LpApproximation μ 1 (fun n z => smoothSeq m f n (X z)) (fun z => f (X z)) :=
  LpApproximation.of_square (fun n => (smoothSeq_smooth hl n).continuous.measurable.comp hX)
    (fun n => (h.smooth hX hf n).zero) (h.zero.integrable (hf.comp hX)) (hac (smoothSeq_ae hl))

variable {d : ℕ} {a : ℝ} {g : ℝ × Cell d → ℝ} {ν : Measure (ℝ × Cell d)} [IsFiniteMeasure ν]

theorem ShiftSquare.time (h : ShiftSquare ν id g C) (hg : Measurable g)
    (ha : 0 < a) : ShiftSquare ν id (timeAverage a g) C := by
  intro b
  let m := (volume : Measure ℝ).restrict (Ioc 0 a)
  have h1 : (∫ _s, a⁻¹ ∂m) = 1 := by
    rw [← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_inv_cancel₀ ha.ne']
  have he : (fun z => timeAverage a g (id z + b)) =
      fun z => ∫ s, a⁻¹ * g (z + (b + (s, 0))) ∂m := by
    funext z
    simp only [timeAverage, id_eq, intervalIntegral.integral_of_le ha.le, integral_const_mul,
      m, ← add_assoc]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun s => by apply congrArg g; exact Prod.ext rfl (add_zero _).symm)
  rw [he]
  refine SquareBound.average (w := fun _ => a⁻¹) (F := fun z s => g (z + (b + (s, 0))))
    (fun _ => (inv_pos.mpr ha).le) measurable_const (integrable_const _) h1 ?_
      (ae_of_all _ fun y => h _)
  exact hg.comp (measurable_fst.add (measurable_const.add
    (measurable_snd.prodMk measurable_const)))

theorem ShiftSquare.time_limit {s : ℕ → ℝ} (h : ShiftSquare ν id g C)
    (hac : ν ≪ cellTimeVolume d) (hg : Measurable g) (hl : LocallyIntegrable g (cellTimeVolume d))
    (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop (𝓝 0)) :
    LpApproximation ν 1 (fun n => timeAverage (s n) g) g := by
  have ht' : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht, Eventually.of_forall hs⟩
  exact LpApproximation.of_square (fun n => timeAverage_measurable hg _)
    (fun n => (h.time hg (hs n)).zero) (h.zero.integrable hg)
    (hac.ae_le ((timeAverage_ae hg hl).mono fun _ hx => hx.comp ht'))


/-- The envelope may be used for observables with a linear growth bound. -/
theorem ShiftSquare.of_le {A B : ℝ} {p : G → ℝ} (h : ShiftSquare μ X f C)
    (hX : Measurable X) (hp : Measurable p)
    (hb : ∀ y, ∀ᵐ z ∂μ, |p (X z + y)| ≤ A * |f (X z + y)| + B) :
    ∃ D, ShiftSquare μ X p D := by
  refine ⟨2 * A ^ 2 * C + ∫ _z, 2 * B ^ 2 ∂μ, fun y => ?_⟩
  have hi := ((h y).1.const_mul (2 * A ^ 2)).add (integrable_const (2 * B ^ 2))
  have he : ∀ᵐ z ∂μ, p (X z + y) ^ 2 ≤ 2 * A ^ 2 * f (X z + y) ^ 2 + 2 * B ^ 2 := by
    filter_upwards [hb y] with z hz
    have hn := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hn
    refine hn.trans ?_
    have he := sq_nonneg (A * |f (X z + y)| - B)
    rw [← sq_abs (f (X z + y))]
    linarith only [he]
  have hpi : Integrable (fun z => p (X z + y) ^ 2) μ := by
    refine hi.mono' ((hp.comp (hX.add_const y)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [he] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  refine ⟨hpi, (integral_mono_ae hpi hi he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ((h y).1.const_mul (2 * A ^ 2)) (integrable_const _),
    integral_const_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h y).2 (by positivity : 0 ≤ 2 * A ^ 2)) _

end JabinWang
