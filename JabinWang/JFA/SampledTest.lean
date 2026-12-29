import JabinWang.JFA.ObserveStep

/-!
# Measurable tests depending on the time grid

The error is controlled after spatial integration by the mass of
one time slice. In particular the lemma works for infinite velocity
volume without a spatial domination assumption on the densities.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} [SigmaFinite m]
    {T C : ℝ} {p : ℝ → Y → ℝ} {u : ℕ → ℝ → Y → ℝ}
    {f : ℝ × Y → ℝ} {F : ℕ → ℝ × Y → ℝ}

def sampled (m : Measure Y) (p : ℝ → Y → ℝ) (f : ℝ × Y → ℝ) (t : ℝ) :=
  observe m (p t) (fun y => f (t,y))

theorem time_ae (m : Measure Y) [SigmaFinite m] (T : ℝ) :
    ∀ᵐ z ∂cylinder m T, z.1 ∈ Icc 0 T :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

theorem bounded_cylinder (hf : Measurable f) (hb : ∀ z : ℝ × Y, z.1 ∈ Icc 0 T → |f z| ≤ C) :
    MemLp f ∞ (cylinder m T) :=
  memLp_top_of_bound hf.aestronglyMeasurable C ((time_ae m T).mono fun z hz =>
    (Real.norm_eq_abs _).le.trans (hb z hz))

theorem sampled_integral (hp : DensityPath m p T) (hf : MemLp f ∞ (cylinder m T)) :
    IntegrableOn (sampled m p f) (Icc 0 T) ∧
      (∫ s in Icc 0 T, sampled m p f s) =
        ∫ z, Function.uncurry p z * f z ∂cylinder m T := by
  have hi : Integrable (fun z => Function.uncurry p z * f z) (cylinder m T) :=
    hp.integrable.mul_of_top_left hf
  rw [cylinder] at hi ⊢
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

theorem sampled_limit (hu : ∀ n, DensityPath m (u n) T)
    (hw : Weak (cylinder m T) refinement (fun n => Function.uncurry (u n)) (Function.uncurry p))
    (hf : Measurable f) (hb : ∀ z : ℝ × Y, z.1 ∈ Icc 0 T → |f z| ≤ C)
    (hF : ∀ n, Measurable (F n)) (hB : ∀ n z, z.1 ∈ Icc 0 T → |F n z| ≤ C)
    {a : ℕ → ℝ} (ha : Tendsto a (refinement : Filter ℕ) (𝓝 0))
    (he : ∀ n z, z.1 ∈ Icc 0 T → |F n z - f z| ≤ a n) :
    Tendsto (fun n => ∫ s in Icc 0 T, sampled m (u n) (F n) s)
      (refinement : Filter ℕ) (𝓝 (∫ z, Function.uncurry p z * f z ∂cylinder m T)) := by
  have htop : MemLp f ∞ (cylinder m T) := bounded_cylinder hf hb
  have hi n := sampled_integral (hu n) htop
  have hj n := sampled_integral (hu n) (bounded_cylinder (hF n) (hB n))
  have hl : Tendsto (fun n => ∫ s in Icc 0 T, sampled m (u n) f s)
      (refinement : Filter ℕ) (𝓝 (∫ z, Function.uncurry p z * f z ∂cylinder m T)) := by
    simp_rw [fun n => (hi n).2]
    exact hw f htop
  apply hl.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => a n * (volume.restrict (Icc 0 T)).real univ) ?_ ?_
  · intro n
    rw [dist_comm,dist_eq_norm,← integral_sub (hj n).1 (hi n).1]
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    have h1 := (hu n).density t ht
    have h2 := hf.comp (measurable_const (a := t) |>.prodMk measurable_id)
    have h3 := (hF n).comp (measurable_const (a := t) |>.prodMk measurable_id)
    exact weighted_sub h1 h3 h2 (weighted_top h1 h2 (C := C) (fun y => hb (t,y) ht))
      (ae_of_all _ fun y => he n (t,y) ht)
  · simpa using ha.mul_const ((volume.restrict (Icc 0 T)).real univ)


end
end JabinWang.JFA.Split
