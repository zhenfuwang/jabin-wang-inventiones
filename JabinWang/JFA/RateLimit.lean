import JabinWang.JFA.SchemeTrace
import JabinWang.JFA.SampledTest

/-!
# Weak limits of the two generator terms

The acceleration may depend on the previous density. Only the values
along the approximation have to converge uniformly to the given drift.
For the Liouville equation the discrepancy is identically zero.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ContDiff Topology

variable {Y ι V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {d : ℕ}
    {e : OrthonormalBasis (Fin d) ℝ V} {X : Coordinates ι Y V}
    {m : Measure Y} {M τ T h : ℝ} {p : Y → ℝ} {hp : Density m p}
    {φ : Y → ℝ} {ψ : ℝ × Y → ℝ} {B : Boundary Y}
    {q : ℝ → Y → ℝ} {w : ι × Fin d → ℝ × Y → ℝ}
    {G : Weighting m} {L : ℝ} (A : Scheme X m e M τ)
open JabinWang.Existence

variable {b : ℝ → Y → ι → V}

def applied (X : Coordinates ι Y V) (e : OrthonormalBasis (Fin d) ℝ V) (τ : ℝ)
    (ψ : ℝ × Y → ℝ) (b : ℝ → Y → ι → V) (z : ℝ × Y) := collision X e τ ψ (b z.1 z.2) z

structure DriftLimit (A : Scheme X m e M τ) (hp : Density m p) (b : ℝ → Y → ι → V)
    (T : ℝ) : Prop where
  measurable : ∀ i, Measurable fun z : ℝ × Y => b z.1 z.2 i
  bound : ∀ t ∈ Icc 0 T, ∀ y i, ‖b t y i‖ ≤ M
  limit : ∃ a : ℕ → ℝ, Tendsto a (refinement : Filter ℕ) (𝓝 0) ∧
    ∀ n t, t ∈ Icc 0 T → ∀ y i, ‖A.force (incoming A.rule hp n t) y i - b t y i‖ ≤ a n

omit [FiniteDimensional ℝ V] [BorelSpace V] [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem DriftLimit.restrict (dB : DriftLimit A hp b T) {t : ℝ} (ht : t ≤ T) :
    DriftLimit A hp b t := by
  obtain ⟨a,ha,he⟩ := dB.limit
  exact ⟨dB.measurable,fun s hs => dB.bound s (Icc_subset_Icc_right ht hs),a,ha,
    fun n s hs => he n s (Icc_subset_Icc_right ht hs)⟩

namespace Scheme

def fieldAt (hp : Density m p) (n : ℕ) := A.drift (incoming A.rule hp n)

omit [FiniteDimensional ℝ V] [BorelSpace V] [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem field_measurable (hp : Density m p) (n : ℕ) (i : ι) :
    Measurable fun z : ℝ × Y => A.fieldAt hp n z.1 z.2 i :=
  (measurable_from_prod_countable_right
    (f := fun w : ℕ × Y => A.force ((A.rule (mesh n)).pre hp w.1) w.2 i)
    (fun k => A.measurable _ ((A.rule (mesh n)).pre_density hp k) i)).comp
      (((measurable_cell (mesh n)).comp measurable_fst).prodMk measurable_snd)

omit [FiniteDimensional ℝ V] [BorelSpace V] [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem field_bound (hp : Density m p) (n : ℕ) (t) (y) (i) :
    ‖A.fieldAt hp n t y i‖ ≤ M :=
  A.bounded _ ((A.rule (mesh n)).before_density hp (mesh n) t) y i

def totalRate (hp : Density m p) (ψ : ℝ × Y → ℝ) (n : ℕ) (s : ℝ) :=
  A.rate hp ψ (mesh n) (cell (mesh n) s) s

variable [SigmaFinite m]

theorem rate_finite (hp : Density m p) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (T : ℝ) (n : ℕ) : IntegrableOn (A.totalRate hp ψ n) (Icc 0 T) := by
  obtain ⟨D,_,hD⟩ := collision_rate A.frame e M τ hd hs
  obtain ⟨C,hC⟩ := flight_rate X hd hs
  have h1 : MemLp (applied X e τ ψ (A.fieldAt hp n)) ⊤ (cylinder m T) :=
    top_of_abs (collision_measurable A.frame e τ hd (A.field_measurable hp n) measurable_id)
      (C := D) fun z => (hD _ (A.field_bound hp n z.1 z.2)).bound z
  have h2 : MemLp (flight X ψ) ⊤ (cylinder m T) :=
    top_of_abs (flight_continuous X hd).measurable hC.bound
  exact (sampled_integral (before_path A.rule hp T n) h1).1.add
    (sampled_integral (after_path A.rule hp T n) h2).1

omit [SigmaFinite m] [FiniteDimensional ℝ V] [BorelSpace V] [FiniteDimensional ℝ Y]
    [BorelSpace Y] in
theorem applied_error (dB : DriftLimit A hp b T) (hd : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) :
    ∃ a : ℕ → ℝ, Tendsto a (refinement : Filter ℕ) (𝓝 0) ∧
      ∀ n z, z.1 ∈ Icc 0 T →
        |applied X e τ ψ (A.fieldAt hp n) z - applied X e τ ψ b z| ≤ a n := by
  obtain ⟨C,hC,hg⟩ := test_bound (hd.fderiv_right (m := ∞) (by simp)) (hs.fderiv ℝ)
  obtain ⟨a,ha,he⟩ := dB.limit
  refine ⟨fun n => C * (Fintype.card ι * a n),by
    simpa using (ha.const_mul (Fintype.card ι : ℝ)).const_mul C,fun n z hz => ?_⟩
  let u := A.fieldAt hp n z.1 z.2
  let v := b z.1 z.2
  have hv : vector X u - vector X v = vector X (u-v) := by
    rw [vector,vector,← Finset.sum_sub_distrib,vector]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (map_sub ((A.frame.linear i).mk' (X.kick i)) (u i) (v i)).symm
  have hf : ‖vector X (u-v)‖ ≤ Fintype.card ι * a n :=
    vector_bound A.frame (he n _ hz z.2)
  unfold applied collision
  rw [add_sub_add_right_eq_sub,← map_sub,Prod.mk_sub_mk,sub_self,hv,← Real.norm_eq_abs]
  refine ((fderiv ℝ ψ z).le_opNorm _).trans (mul_le_mul (hg z) ?_ (norm_nonneg _) hC)
  simpa [Prod.norm_def] using hf

end Scheme


end
end JabinWang.JFA.Split
