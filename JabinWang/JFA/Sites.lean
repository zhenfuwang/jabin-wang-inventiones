import JabinWang.JFA.FloorComparison

/-!
# One-site and many-site observables

The ambient volume is the one-site volume for the Vlasov equation and
the product volume for the Liouville equation. This common notation
allows the same log tests in both cases.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {ι Y Z : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace Z]
  {m : Measure Y} {μ : Measure Z} {x : Y → ι → Z} {q : Z → ℝ} {B : ℝ}

def siteProd (x : Y → ι → Z) (f : Z → ℝ) (y : Y) := ∏ i, f (x y i)

def siteSum (x : Y → ι → Z) (f : Z → ℝ) (y : Y) := ∑ i, f (x y i)

/-- The integration rules for the underlying volume, before weighting
by any particle density. -/
structure Sites (m : Measure Y) (μ : Measure Z) (x : Y → ι → Z) : Prop where
  measurable : ∀ i, Measurable fun y => x y i
  product : ∀ f : Z → ℝ, Integrable f μ →
    Integrable (siteProd x f) m ∧ (∫ y, siteProd x f y ∂m) = (∫ z, f z ∂μ) ^ Fintype.card ι

def oneSite (z : Z) (_ : Unit) := z

theorem sites_one (μ : Measure Z) : Sites μ μ oneSite := by
  refine ⟨fun _ => measurable_id, fun f hf => ?_⟩
  have he : siteProd oneSite f = f := by funext z; simp [siteProd, oneSite]
  rw [he]
  exact ⟨hf, by simp⟩

theorem sites_particles (μ : Measure Z) [SigmaFinite μ] (N : ℕ) :
    Sites (iid μ N) μ (fun z i => z i) := by
  refine ⟨measurable_pi_apply,fun f hf => ?_⟩
  exact ⟨Integrable.fintype_prod (f := fun _ => f) fun _ => hf,
    by simp [siteProd,iid,integral_fintype_prod_eq_pow]⟩

theorem Sites.prod_measurable (hx : Sites m μ x) (hq : Measurable q) :
    Measurable (siteProd x q) :=
  Finset.measurable_prod (f := fun i (y : Y) => q (x y i)) Finset.univ fun i _ =>
    hq.comp (hx.measurable i)

theorem Sites.density (hx : Sites m μ x) (hq : Density μ q) : Density m (siteProd x q) :=
  ⟨hx.prod_measurable hq.measurable, fun _ => Finset.prod_nonneg fun _ _ => hq.nonneg _,
    by rw [(hx.product q hq.integrable).2,hq.mass,one_pow]⟩

/-- The size of the additive floor. -/
def level (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem level_pos (n : ℕ) : 0 < level n := by unfold level; positivity

theorem level_le_one (n : ℕ) : level n ≤ 1 := by
  unfold level
  rw [div_le_one (by positivity)]
  simp

theorem level_limit : Tendsto level atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def raised (n : ℕ) (q : Z → ℝ) (z : Z) := q z + level n

theorem raised_pos (hq : Density μ q) (n : ℕ) (z : Z) : 0 < raised n q z :=
  add_pos_of_nonneg_of_pos (hq.nonneg z) (level_pos n)

theorem Sites.floors (hx : Sites m μ x) (hq : Density μ q) (hb : ∀ z, q z ≤ B) :
    Floors (siteProd x q) (fun n => siteProd x (raised n q)) ((B + 1) ^ Fintype.card ι) := by
  refine ⟨fun n => hx.prod_measurable (hq.measurable.add_const _), ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨level n ^ Fintype.card ι,pow_pos (level_pos _) _,fun y => ?_⟩
    have h : (∏ _i : ι, level n) ≤ siteProd x (raised n q) y :=
      Finset.prod_le_prod (fun _ _ => (level_pos _).le) fun _ _ =>
        le_add_of_nonneg_left (hq.nonneg _)
    simpa using h
  · intro n y
    have h : siteProd x (raised n q) y ≤ ∏ _i : ι, (B + 1) :=
      Finset.prod_le_prod (fun _ _ => (raised_pos hq _ _).le)
        (fun _ _ => add_le_add (hb _) (level_le_one _))
    simpa using h
  · exact fun n y => Finset.prod_le_prod (fun _ _ => hq.nonneg _)
      (fun _ _ => le_add_of_nonneg_right (level_pos _).le)
  · intro y
    refine tendsto_finset_prod (f := fun i n => raised n q (x y i)) _ fun i _ => ?_
    simpa [raised] using level_limit.const_add (q (x y i))

omit [MeasurableSpace Y] [MeasurableSpace Z] in
theorem log_siteProd (h : ∀ z, 0 < q z) (x : Y → ι → Z) (y : Y) :
    Real.log (siteProd x q y) = siteSum x (fun z => Real.log (q z)) y :=
  Real.log_prod _ _ (fun _ _ => (h _).ne')

omit [MeasurableSpace Z] in
theorem site_positive {P : Measure Y} (hq : ∀ z, 0 ≤ q z)
    (hh : ∀ᵐ y ∂P, 0 < siteProd x q y) :
    ∀ᵐ y ∂P, ∀ i, 0 < q (x y i) := by
  filter_upwards [hh] with y hy
  intro i
  exact (hq _).lt_of_ne (fun he => hy.ne'
    (Finset.prod_eq_zero (Finset.mem_univ i) he.symm))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Z → V}

/-- The score of q + η, written using the weak identity ∇ᵥ q = q S. -/
def raisedScore (n : ℕ) (q : Z → ℝ) (S : Z → V) (z : Z) :=
  (q z / raised n q z) • S z

theorem shrink_mem (hq : Density μ q) (n : ℕ) (z : Z) :
    q z / raised n q z ∈ Icc (0 : ℝ) 1 := by
  have hp := raised_pos hq n z
  exact ⟨div_nonneg (hq.nonneg z) hp.le, (div_le_one hp).mpr
    (le_add_of_nonneg_right (level_pos n).le)⟩

theorem raisedScore_le (hq : Density μ q) (n : ℕ) (S : Z → V) (z : Z) :
    ‖raisedScore n q S z‖ ≤ ‖S z‖ := by
  rw [raisedScore,norm_smul,Real.norm_of_nonneg (shrink_mem hq n z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (shrink_mem hq n z).2

omit [MeasurableSpace Z] in
theorem raisedScore_limit (S : Z → V) {z : Z} (hz : 0 < q z) :
    Tendsto (fun n => raisedScore n q S z) atTop (𝓝 (S z)) := by
  have h : Tendsto (fun n => raised n q z) atTop (𝓝 (q z)) := by
    simpa [raised] using level_limit.const_add (q z)
  simpa [raisedScore, div_self hz.ne'] using
    ((tendsto_const_nhds (x := q z)).div h hz.ne').smul_const (S z)

theorem raised_exponential (hq : Density μ q) (n : ℕ) (S : Z → V) (δ : ℝ) (z : Z) :
    raised n q z * Real.exp (δ * ‖raisedScore n q S z‖) ≤
      q z * Real.exp (δ * ‖S z‖) + level n := by
  have hp := raised_pos hq n z
  have hn := (shrink_mem hq n z).1
  have hc := convexOn_exp.2 (x := δ * ‖S z‖) (y := 0) (mem_univ _) (mem_univ _)
    hn (div_nonneg (level_pos n).le hp.le)
    (by rw [← add_div]; exact div_self hp.ne')
  rw [raisedScore, norm_smul, Real.norm_of_nonneg hn]
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hc
  rw [mul_left_comm δ]
  refine (mul_le_mul_of_nonneg_left hc hp.le).trans_eq ?_
  field_simp

end
end JabinWang.JFA
