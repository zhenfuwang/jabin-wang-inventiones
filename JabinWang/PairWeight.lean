import JabinWang.ParticleSquare

/-!
# Translation identities for rough pair potentials

Regularize the potential first, keeping the one-particle test smooth.
Then approximate the test itself. Only its derivative needs convergence
in the observed L¹ space. At no point is a bound on the derivative of
the regularized pair potential required.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
  {X Y : Ω → Cell d} {u v : Fin d → Ω → ℝ} {g V D : Cell d → ℝ}
  {K G C : ℝ} {j : Fin d}

theorem bounded_cell_local (hm : Measurable g) (hb : ∀ x, |g x| ≤ G) :
    LocallyIntegrable g volume :=
  (locallyIntegrable_const G).mono hm.aestronglyMeasurable
    (ae_of_all _ fun x => (hb x).trans (Real.le_norm_self _))

theorem bounded_cell_comp (μ : Measure Ω) (hX : Measurable X)
    (hm : Measurable g) (hb : ∀ x, |g x| ≤ G) :
    MemLp (fun z => g (X z)) ⊤ μ :=
  memLp_top_of_bound (hm.comp hX).aestronglyMeasurable G (ae_of_all _ fun _ => hb _)

private theorem tendsto_cell_weight {f : Ω → ℝ}
    (hf : Integrable f μ) (hX : Measurable X)
    (hac : ∀ {p : Cell d → Prop}, (∀ᵐ x ∂volume, p x) → ∀ᵐ z ∂μ, p (X z))
    (hm : Measurable g) (hb : ∀ x, |g x| ≤ G) :
    Tendsto (fun n => ∫ z, f z * smoothSeq volume g n (X z) ∂μ)
      atTop (𝓝 (∫ z, f z * g (X z) ∂μ)) := by
  have hl := bounded_cell_local hm hb
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖ * G) (fun n =>
    hf.aestronglyMeasurable.mul (((smoothSeq_smooth hl n).continuous.measurable.comp
      hX).aestronglyMeasurable)) (hf.norm.mul_const G) (fun n => ae_of_all _ fun z => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (smoothSeq_bound hb n _) (norm_nonneg _)
  · exact (hac (smoothSeq_ae hl)).mono fun _ hz => hz.const_mul _

variable [IsFiniteMeasure μ]

theorem PairTranslation.bounded (h : PairTranslation μ X Y u v) (hX : Measurable X)
    (hY : Measurable Y) (hu : Integrable (u j) μ) (hv : Integrable (v j) μ)
    (hac : ∀ {p : Cell d → Prop}, (∀ᵐ x ∂volume, p x) → ∀ᵐ z ∂μ, p (X z - Y z))
    (hm : Measurable V) (hp : ∀ b : Fin d → ℤ, Function.Periodic V (fun l => (b l : ℝ)))
    (hb : ∀ x, |V x| ≤ K) (hg : PeriodicTest g) :
    (∫ z, cellPartial j g (X z) * V (X z - Y z) ∂μ) =
      -(∫ z, u j z * g (X z) * V (X z - Y z) ∂μ) -
       (∫ z, v j z * g (X z) * V (X z - Y z) ∂μ) := by
  have hD := ((hg.partial j).memLp_comp μ hX).integrable le_top
  have hgu : Integrable (fun z => u j z * g (X z)) μ := hu.mul_of_top_left (hg.memLp_comp μ hX)
  have hgv : Integrable (fun z => v j z * g (X z)) μ := hv.mul_of_top_left (hg.memLp_comp μ hX)
  have ht := tendsto_cell_weight hD (hX.sub hY) hac hm hb
  have ht' := (tendsto_cell_weight hgu (hX.sub hY) hac hm hb).neg.sub
    (tendsto_cell_weight hgv (hX.sub hY) hac hm hb)
  apply tendsto_nhds_unique ht
  refine ht'.congr' (Eventually.of_forall fun n => ?_)
  simpa only [mul_assoc] using (h j g _ hg (smoothSeq_potential hm hp hb n)).symm

/-- Moving a derivative to the second particle. The same statement also
applies to a product of the particle and reference laws. -/
theorem PairTranslation.by_parts (h : PairTranslation μ X Y u v)
    (hX : Measurable X) (hY : Measurable Y)
    (hu : Integrable (u j) μ) (hv : Integrable (v j) μ)
    (hac : ∀ {p : Cell d → Prop}, (∀ᵐ x ∂volume, p x) → ∀ᵐ z ∂μ, p (X z - Y z))
    (hxc : ∀ {p : Cell d → Prop}, (∀ᵐ x ∂volume, p x) → ∀ᵐ z ∂μ, p (X z))
    (hm : Measurable V) (hp : ∀ b : Fin d → ℤ, Function.Periodic V (fun l => (b l : ℝ)))
    (hb : ∀ x, |V x| ≤ K) (hgm : Measurable g)
    (hgp : ∀ b : Fin d → ℤ, Function.Periodic g (fun l => (b l : ℝ)))
    (hgb : ∀ x, |g x| ≤ G) (hD : Measurable D) (hDl : LocallyIntegrable D volume)
    (hweak : WeakPartial volume g D (Pi.single j 1))
    (hsq : ShiftSquare μ X D C) :
    (∫ z, (u j z * g (X z) + D (X z)) * V (X z - Y z) ∂μ) =
      -(∫ z, v j z * g (X z) * V (X z - Y z) ∂μ) := by
  let A := fun z => V (X z - Y z)
  have hA : MemLp A ⊤ μ := bounded_cell_comp μ (hX.sub hY) hm hb
  have hi {w : Ω → ℝ} (hw : Integrable w μ) : Integrable (fun z => w z * A z) μ :=
    hw.mul_of_top_left hA
  have ht := hsq.smooth_limit hX hxc hD hDl
  have ht' : Tendsto (fun n => ∫ z, A z * smoothSeq volume D n (X z) ∂μ)
      atTop (𝓝 (∫ z, A z * D (X z) ∂μ)) :=
    (ht.smul_of_bounded hA).integral
  have ha := tendsto_cell_weight (hi hu) hX hxc hgm hgb
  have hb' := tendsto_cell_weight (hi hv) hX hxc hgm hgb
  have hid : (∫ z, A z * D (X z) ∂μ) =
      -(∫ z, u j z * A z * g (X z) ∂μ) - ∫ z, v j z * A z * g (X z) ∂μ := by
    apply tendsto_nhds_unique ht'
    refine (ha.neg.sub hb').congr' (Eventually.of_forall fun n => ?_)
    have he := h.bounded hX hY hu hv hac hm hp hb (smoothSeq_potential hgm hgp hgb n)
    simp only [cellPartial, hweak.smoothSeq (bounded_cell_local hgm hgb)] at he
    simpa only [A, mul_comm, mul_left_comm, mul_assoc] using he.symm
  have hgu : Integrable (fun z => u j z * g (X z)) μ :=
    hu.mul_of_top_left (bounded_cell_comp μ hX hgm hgb)
  simp only [add_mul]
  rw [integral_add (hi hgu) (hi (memLp_one_iff_integrable.mp ht.limit))]
  simp only [A, mul_comm, mul_left_comm, mul_assoc] at hid ⊢
  linarith only [hid]

end JabinWang
