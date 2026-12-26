import JabinWang.FirstOrderSize
import JabinWang.DivergenceSize
import JabinWang.SobolevReference
import JabinWang.TransposedKernel

/-!
# Representatives with the intrinsic first-order bound

A countable sequence of upper bounds recovers the essential supremum
itself. Clipping the gradient at this value preserves all weak derivatives.
The Hessian is used only in a fixed finite power.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ} {r v : ℝ → Cell d → ℝ} {P Q : ℝ → InteractionFields (Cell d) d}
  {t c M K G A : ℝ} {E : Type*} {R : ReferenceEquation (Cell d) E}

/-- The infimum in the first-order size is an essential bound. -/
theorem SobolevSlab.firstOrderSize_bound (hr : SobolevSlab r P t c M) (hM : 0 ≤ M) :
    FirstOrderBound r P t (firstOrderSize r P t) := by
  let G := firstOrderSize r P t
  let u := fun n : ℕ => G + 1 / ((n : ℝ) + 1)
  have hl : Tendsto u atTop (𝓝 G) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := G)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h (n : ℕ) : FirstOrderBound r P t (u n) := by
    obtain ⟨B, ⟨_, hb⟩, hlt⟩ := exists_lt_of_csInf_lt
      (show {B | 0 ≤ B ∧ FirstOrderBound r P t B}.Nonempty from hr.firstOrderBound hM)
      (show G < u n from lt_add_of_pos_right _ (by positivity))
    filter_upwards [hb] with s hs
    filter_upwards [hs] with x hx
    exact ⟨hx.1.trans hlt.le, fun j => (hx.2 j).trans hlt.le⟩
  filter_upwards [ae_all_iff.mpr h] with s hs
  filter_upwards [ae_all_iff.mpr hs] with x hx
  exact ⟨ge_of_tendsto' hl fun n => (hx n).1, fun j => ge_of_tendsto' hl fun n => (hx n).2 j⟩

/-- Transport the cell norm to an equivalent measurable periodic function. -/
theorem CellLp.congr {f g : Cell d → ℝ} (h : CellLp f M)
    (he : g =ᵐ[volume] f) (hm : Measurable g)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic g (fun j => (b j : ℝ))) : CellLp g M := by
  have he' : g =ᵐ[torusVolume d] f := ae_restrict_of_ae he
  refine ⟨hm, hp, (memLp_congr_ae he').mpr h.mem, ?_⟩
  rw [eLpNorm_congr_ae he']
  exact h.bound

namespace FirstOrder

/-- The selected gradient has a pointwise bound and is periodic on good
slices. Both facts are needed for the transposed interaction. -/
structure Representatives (P Q : ℝ → InteractionFields (Cell d) d) (t M G : ℝ) : Prop
    extends SobolevFields P Q t M where
  bound : ∀ s j x, |(Q s).grad j x| ≤ G
  grad_periodic : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ j b,
    Function.Periodic ((Q s).grad j) (fun i => ((b : Fin d → ℤ) i : ℝ))

/-- The additional clipping does not change the Sobolev class. -/
theorem representatives (hr : SobolevSlab r P t c M) (hM : 0 ≤ M)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hG : 0 ≤ G) (hb : FirstOrderBound r P t G) :
    ∃ Q, Representatives P Q t M G := by
  obtain ⟨D, hd, _⟩ := hr.fields hM (p := fun _ => True) (ae_of_all _ fun _ => trivial)
  let B := min G (sobolevGradientBound d M)
  have hB : 0 ≤ B := le_min hG (sobolevGradientBound_nonneg d M)
  let Q : ℝ → InteractionFields (Cell d) d := fun s =>
    { D s with grad := fun j x => max (-B) (min B ((P s).grad j x)) }
  have hq (s j x) : |(Q s).grad j x| ≤ B :=
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_left _ _)⟩
  refine ⟨Q, ⟨hd.vector, hd.matrix, fun j => measurable_const.max
    (measurable_const.min (hg j)), hd.hess, hd.periodic,
    fun s j x => (hq s j x).trans (min_le_right _ _), ?_, hd.hess_eq, hd.hessian_bound⟩,
    fun s j x => (hq s j x).trans (min_le_left _ _), ?_⟩
  · filter_upwards [hr.spatial, hb] with s hs hbs
    intro j
    have hgj := periodic_ae_of_cell (p := fun a => |a| ≤ G) (hs.grad j).periodic
      (hbs.mono fun _ hx => hx.2 j)
    filter_upwards [hgj, hs.gradient j] with x hx hx'
    have hxB : |(P s).grad j x| ≤ B := le_min hx (by simpa only [Real.norm_eq_abs] using hx')
    simp only [Q, min_eq_right (abs_le.mp hxB).2, max_eq_right (abs_le.mp hxB).1]
  · filter_upwards [hr.spatial] with s hs
    intro j b x
    simp only [Q, (hs.grad j).periodic b x]

namespace Representatives

theorem bounds (hq : Representatives P Q t M G) (hp : PotentialBounds P t K)
    (s) (hs : s ∈ Icc 0 t) : (Q s).FirstOrderBounds K G :=
  ⟨by rw [hq.matrix]; exact hp.matrix_meas s hs,
    by rw [hq.matrix]; exact hp.matrix_bound s hs,
    by rw [hq.vector]; exact hp.vector_meas s hs,
    by rw [hq.vector]; exact hp.vector_bound s hs, hq.bound s⟩

/-- Transfer the finite power through the almost everywhere identification
of every Hessian component. -/
theorem power (hq : Representatives P Q t M G) (h : HessianPower P t A) :
    HessianPower Q t A := by
  filter_upwards [hq.hess_eq, h, ae_restrict_mem measurableSet_Icc] with s he hs hst
  apply hs.congr
  · filter_upwards [ae_all_iff.mpr he] with x hx
    simp only [hessianSum, hx]
  · exact (Finset.measurable_sum _ fun k _ => continuous_abs.measurable.comp
      ((hq.hess k).comp measurable_prodMk_left)).pow_const 2
  · intro b x
    simp only [hessianSum, fun k => hq.periodic s hst k b x]

/-- The continuous density and the chosen fields still satisfy the
fixed-exponent Sobolev identities and bounds. -/
theorem spatial (hq : Representatives P Q t M G) (hr : SobolevSlab r P t c M)
    (hv : SobolevReference r v P Q R t c M) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∃ B, SpatialSobolev (v s) (Q s) B := by
  filter_upwards [hr.spatial, hv.agree, hq.grad_eq, hq.hess_eq, hq.grad_periodic,
    hv.slab.spatial, ae_restrict_mem measurableSet_Icc] with s hs hv' hg hh hp hw hst
  exact ⟨M, hs.density.congr hv' hv.slab.measurable.of_uncurry_left (hv.slab.periodic s hst),
    fun j => (hs.grad j).congr (hg j) ((hq.grad j).comp measurable_prodMk_left) (hp j),
    fun k => (hs.hess k).congr (hh k) ((hq.hess k).comp measurable_prodMk_left)
      (hq.periodic s hst k), hw⟩

/-- Reuse the weak double divergence tested against the original Hessian. -/
theorem pairMatrix (hq : Representatives P Q t M G) (hp : PotentialBounds P t K)
    {W U} {κ : KernelDistribution d} (hk : KernelSplit κ W U K)
    (hW : ∀ s, (P s).V = translatedMatrix W) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), PairMatrix (Q s) K := by
  filter_upwards [hq.hess_eq, hp.column] with s he hc
  constructor
  · intro k
    rw [hq.matrix, hW]
    exact ⟨W (row k) (col k), hk.matrix_meas _ _, hk.matrix_per _ _, hk.matrix_bound _ _,
      hk.matrix_zero _ _, rfl⟩
  · intro y
    rw [hq.matrix]
    refine Eq.trans (integral_congr_ae ?_) (hc y)
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr he)] with x hx
    simp only [hx]

end Representatives
end FirstOrder
end JabinWang
