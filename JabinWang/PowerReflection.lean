import JabinWang.MaterialRegularity
import JabinWang.PowerMaterial

/-!
# Reflected logarithmic tests from a single Hessian power

The envelope is the sum of the absolute values of the reflected Hessian
entries. The freezing time is chosen in the intersection of the full
measure sets for the spatial derivatives, the power bound, the material
equation and the transport estimate.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {t c G M σ a : ℝ} {e : Fin d → E} {b : Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E}

/-- Sum of the absolute values of the weak second derivatives. -/
noncomputable def hessianSum (D : InteractionFields (Cell d) d) (x : Cell d) : ℝ :=
  ∑ k, |D.hess k x|

/-- The squared Hessian magnitude belongs to L^(d+1) uniformly in time.
This is a single finite spatial exponent on the original Hessian. -/
def HessianPower (P : ℝ → InteractionFields (Cell d) d) (t M : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), CellLp (fun x => hessianSum (P s) x ^ 2) M

theorem hessianSum_nonneg (D : InteractionFields (Cell d) d) (x : Cell d) :
    0 ≤ hessianSum D x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem hessianSum_entry (D : InteractionFields (Cell d) d) (k : Fin (d * d)) (x : Cell d) :
    |D.hess k x| ≤ hessianSum D x :=
  Finset.single_le_sum (f := fun j => |D.hess j x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

/-- The same reflection construction works with a finite power. The bound
on the ordinary time derivative includes the original transport envelope. -/
theorem ReferenceSlab.extendPower (h : ReferenceSlab r P R t) (ht : 0 < t)
    (he : Orthonormal ℝ e) (hc : 0 < c) (hlo : ∀ s ∈ Icc 0 t, ∀ x, c ≤ r s x)
    (hg : ∀ s ∈ Icc 0 t, ∀ j x, |(P s).grad j x| ≤ G)
    (hlp : HessianPower P t M)
    (heq : SlabEquation r P (materialEquation P e R) e σ t)
    (htime : ReferenceTimeEquation r R.dt t)
    (hd : StronglyMeasurable (Function.uncurry R.drift))
    (hi : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x, ‖R.drift s x‖ ≤ b x) :
    ∃ H, ∃ hH : PowerEnvelope H M, ∃ r' P', ∃ R' : ReferenceEquation (Cell d) E, ∃ p,
      MaterialLog r' P' e R' p (fun x => (∑ _ : Fin d, b x * G) / c)
        (affineClass H hH.locallyIntegrable) ∧
      EqOn r' r (Icc 0 t) ∧ EqOn P' P (Icc 0 t) ∧ EqOn R'.dt R.dt (Icc 0 t) ∧
      R'.drift = R.drift := by
  obtain ⟨B, hB⟩ := heq.timeGrowth
  obtain ⟨a, hgood, ha⟩ := (Measure.dense_of_ae
    (ae_imp_of_ae_restrict (((h.spatial.and hB).and hb).and hlp))).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr ht)
  obtain ⟨⟨⟨hsp, ha'⟩, hba⟩, hlpa⟩ := hgood (Ioo_subset_Icc_self ha)
  let H := fun z : ℝ × Cell d => hessianSum (P (reflectedTime t a z.1)) z.2
  have hm : Measurable (fun z : ℝ × Cell d => (reflectedTime t a z.1, z.2)) :=
    ((continuous_reflectedTime ha).measurable.comp measurable_fst).prodMk measurable_snd
  have hh (k) : Measurable (fun z : ℝ × Cell d => (P (reflectedTime t a z.1)).hess k z.2) :=
    (h.hess k).comp hm
  have hH : PowerEnvelope H M := by
    refine ⟨Finset.measurable_sum _ fun k _ => continuous_abs.measurable.comp (hh k), ?_, ?_⟩
    · intro b z
      simp only [H, hessianSum, Prod.fst_add, Prod.snd_add, add_zero]
      exact Finset.sum_congr rfl fun k _ => congrArg abs
        (h.hess_periodic _ (reflectedTime_mem ha z.1) k b z.2)
    · exact ae_reflectedTime ha hlpa hlp
  let L := affineClass H hH.locallyIntegrable
  refine ⟨H, hH, h.extendMaterial_at ht he hc hlo hg htime hi hb ha hsp hba L ?_ ?_⟩
  · let F := Function.uncurry (reflectEquation (materialEquation P e R) t a).dt
    have hmt : Measurable F := ((measurable_reflectedSign t a).comp measurable_fst).mul
      ((materialEquation_time_measurable h.time hd h.grad).comp hm)
    refine ⟨hmt, |σ|, B, ?_⟩
    have hle : MeasurableSet {z | |F z| ≤ |σ| * |H z| + B} :=
      measurableSet_le (continuous_abs.measurable.comp hmt) ((measurable_const.mul (continuous_abs.measurable.comp hH.measurable)).add measurable_const)
    refine (Measure.ae_prod_iff_ae_ae (p := fun z => |F z| ≤ |σ| * |H z| + B) hle).mpr ?_
    have haux : ∀ᵐ s ∂volume, ∀ᵐ x ∂(volume : Measure (Cell d)),
        |(materialEquation P e R).dt (reflectedTime t a s) x| ≤ |σ| * H (s, x) + B :=
      ae_reflectedTime (P := fun q => ∀ᵐ x ∂(volume : Measure (Cell d)),
        |(materialEquation P e R).dt q x| ≤ |σ| * hessianSum (P q) x + B) ha ha' hB
    filter_upwards [haux] with s hs
    filter_upwards [hs] with x hx
    change |reflectedSign t a s * (materialEquation P e R).dt (reflectedTime t a s) x| ≤
      |σ| * |H (s, x)| + B
    rw [abs_mul, abs_of_nonneg (show 0 ≤ H (s, x) from hessianSum_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_reflectedSign_le t a s)).trans hx
  · intro k
    refine ⟨hh k, 1, 0, ae_of_all _ fun z => ?_⟩
    rw [one_mul, add_zero]
    exact (hessianSum_entry _ k _).trans (le_abs_self _)

end JabinWang
