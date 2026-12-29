import JabinWang.JFA.WalkPath

/-!
# Iteration of a Lyapunov estimate

Two bounds are needed, one on the average over velocity translations
and the other on deterministic free streaming. The former already gives
integrability of every summand, even on a space of infinite volume.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {Y J : Type*} [MeasurableSpace Y] {m : Measure Y} {p f g : Y → ℝ}
    {B C A h t T : ℝ}

structure Moment (m : Measure Y) (p f : Y → ℝ) (B : ℝ) : Prop where
  integrable : Integrable (fun y => p y * f y) m
  bound : (∫ y, p y * f y ∂m) ≤ B

theorem Moment.mono (hf : Moment m p f B) (hle : B ≤ C) : Moment m p f C :=
  ⟨hf.integrable,hf.bound.trans hle⟩

theorem Moment.nonneg (hf : Moment m p f B) (hp : Density m p) (hn : ∀ y, 0 ≤ f y) :
    0 ≤ B := (integral_nonneg fun y => mul_nonneg (hp.nonneg y) (hn y)).trans hf.bound

theorem Moment.dominate (hf : Moment m p f B) (hp : Density m p) (hg : Measurable g)
    (hn : ∀ y, 0 ≤ g y) (hA : 0 ≤ A) (h : ∀ y, g y ≤ f y * A) :
    Moment m p g (B * A) := by
  have hb (y) : p y * g y ≤ p y * f y * A := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h y) (hp.nonneg y)
  have hi := (hf.integrable.mul_const A).mono'
    (hp.measurable.mul hg).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg y) (hn y))]
      exact hb y)
  refine ⟨hi, (integral_mono hi (hf.integrable.mul_const A) hb).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hf.bound hA

theorem Moment.push (hf : Moment m p f B) (hp : Density m p)
    (hm : Measurable f) (hn : ∀ y, 0 ≤ f y) (D : Shuffle m)
    (hA : 0 ≤ A) (h : ∀ y, f (D.fwd y) ≤ f y * A) :
    Moment m (D.push p) f (B * A) := by
  have h' := hf.dominate hp (hm.comp D.mp.measurable) (fun _ => hn _) hA h
  exact ⟨(D.weighted hp.measurable hm).mpr h'.integrable,
    (D.change hp.measurable hm).le.trans h'.bound⟩

variable [Fintype J] [DecidableEq J]

theorem Moment.advance (hf : Moment m p f B) (hp : Density m p)
    (hm : Measurable f) (hn : ∀ y, 0 ≤ f y) (S : (J → Bool) → Shuffle m)
    (hA : 0 ≤ A) (h : ∀ y, (𝔼 ω, f ((S ω).fwd y)) ≤ f y * A) :
    Moment m (advance S p) f (B * A) := by
  let F (ω) := f ∘ (S ω).fwd
  have hF ω : Measurable (F ω) := hm.comp (S ω).mp.measurable
  have hg := hf.dominate hp (measurable_avg hF)
    (fun y => Finset.expect_nonneg fun _ _ => hn _) hA h
  have hu (ω) : Integrable (fun y => p y * f ((S ω).fwd y)) m := by
    have hcard : (0 : ℝ) ≤ Fintype.card (J → Bool) := by positivity
    refine (hg.dominate hp (hF ω) (fun _ => hn _) hcard fun y => ?_).integrable
    rw [mul_comm, Fintype.card_mul_expect]
    exact Finset.single_le_sum (f := fun i => F i y) (fun _ _ => hn _) (Finset.mem_univ ω)
  obtain ⟨hi,he⟩ := advance_integral S hp hm hu
  exact ⟨hi,he.le.trans hg.bound⟩

/-- Multiplicative bounds for the two substeps, with rates independent
of the number of steps. -/
structure Lyapunov (R : Rule m J) (h : ℝ) (f : Y → ℝ) (C A : ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ y, 0 ≤ f y
  velocity : ∀ p hp y, (𝔼 ω, f ((R.kick p hp ω).fwd y)) ≤ f y * Real.exp (C*h)
  streaming : ∀ y, f (R.stream.fwd y) ≤ f y * Real.exp (A*h)
  first : 0 ≤ C
  second : 0 ≤ A

namespace Lyapunov
variable {R : Rule m J} (L : Lyapunov R h f C A) (hp : Density m p) (hf : Moment m p f B)
include L hf

theorem pre (n : ℕ) : Moment m (R.pre hp n) f (B * Real.exp ((C+A) * node h n)) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    have h1 := ih.advance (R.pre_density hp n) L.measurable L.nonneg (R.shifts hp n)
      (Real.exp_pos _).le (L.velocity _ _)
    have h2 := h1.push (R.post_density hp n) L.measurable L.nonneg R.stream
      (Real.exp_pos _).le L.streaming
    apply h2.mono
    rw [mul_assoc B,← Real.exp_add,mul_assoc B,← Real.exp_add,node_succ]
    exact le_of_eq (by ring_nf)

theorem post (n : ℕ) : Moment m (R.post hp n) f
    (B * Real.exp ((C+A) * node h n + C*h)) := by
  rw [Real.exp_add,← mul_assoc]
  exact (L.pre hp hf n).advance (R.pre_density hp n) L.measurable L.nonneg (R.shifts hp n)
    (Real.exp_pos _).le (L.velocity _ _)

theorem uniform (hh : 0 < h) (hle : h ≤ 1) (ht : t ∈ Icc 0 T) :
    Moment m (R.before hp h t) f (B * Real.exp ((C+A)*T+C)) ∧
    Moment m (R.after hp h t) f (B * Real.exp ((C+A)*T+C)) := by
  have h1 := mul_le_mul_of_nonneg_left ((in_cell hh ht.1).1.trans ht.2)
    (add_nonneg L.first L.second)
  have h2 := mul_le_of_le_one_right L.first hle
  have hB := hf.nonneg hp L.nonneg
  exact ⟨(L.pre hp hf (cell h t)).mono (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (h1.trans (le_add_of_nonneg_right L.first))) hB),
    (L.post hp hf (cell h t)).mono (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (add_le_add h1 h2)) hB)⟩

end Lyapunov

end
end JabinWang.JFA.Split
