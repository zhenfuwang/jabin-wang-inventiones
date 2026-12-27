import JabinWang.EnergyAverages
import JabinWang.RelativeTests

/-!
# Testing the averaged heat operators by the density difference
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

variable {d : ℕ} {s t T σ τ c b B C M L R S B' C' : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {K : Fin d → Cell d → ℝ} {f D : Cell d → ℝ}
  {p q a z : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}
  {h : ℕ → ℝ}

noncomputable def work (p q a z : ℝ × Cell d → ℝ)
    (P Q : ℝ → Fin d → Cell d → ℝ) (τ σ t : ℝ) : ℝ :=
  pair (fun y => a y - z y) (fun y => p y - q y) t -
    ∑ j, pair (fun y => τ * coord P j y - σ * coord Q j y)
      (fun y => coord P j y - coord Q j y) t

noncomputable def averagedWork (p q a z : ℝ × Cell d → ℝ)
    (P Q : ℝ → Fin d → Cell d → ℝ) (τ σ r : ℝ) :=
  work (timeAverage r p) (timeAverage r q) (timeAverage r a) (timeAverage r z)
    (averageGradient r P) (averageGradient r Q) τ σ

omit [InnerProductSpace ℝ E] in
theorem work_limit (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    (ha : SourceControl F a R) (hz : SourceControl F z S)
    (hf : Integrable (fun x => ‖F x‖) (torusVolume d))
    (τ σ : ℝ) (hh : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝[>] 0)) (hs : 0 ≤ s) :
    Integrated (fun n => averagedWork p q a z P Q τ σ (h n)) (work p q a z P Q τ σ) s := by
  have hd := (Approx.density hp hh ht).sub (Approx.density hq hh ht)
  have hm := (Approx.source ha hh ht).sub (Approx.source hz hh ht)
  have hi := (integrable_const (1 : ℝ)).add'' hf
  have hu := hm.product hd ((hi.const_mul R).add'' (hi.const_mul S)) hs
  have hj (j : Fin d) :=
    let h₁ := Approx.gradient hp j hh ht
    let h₂ := Approx.gradient hq j hh ht
    ((h₁.scale τ).sub (h₂.scale σ)).product (h₁.sub h₂) (integrable_const _) hs
  exact hu.sub (Integrated.sum hj)

theorem regular_test (hp : RegularDensity p P c B C) (t : ℝ) :
    RelativeFlow.Test (fun x => p (t,x)) (P t) := by
  have hr := hp.slices t
  exact RelativeFlow.Test.of_weak
    ⟨hr.continuous.measurable,B,fun x => hp.bounded (t,x)⟩
    (fun j => ⟨hr.measurable j,C,hr.bound j⟩) hr.periodic hr.weak_cover

private theorem of_cell {V : Fin d → Cell d → ℝ} {k : Cell d → ℝ}
    (h : CellDivergence V k) : RelativeFlow.Divergence V k :=
  ⟨fun j => (h.bounded j).integrable le_top,h.integrable,h.parts⟩

private theorem quotient_integrable (hp : RegularDensity p P c B C) (r t : ℝ) :
    Integrable (fun x => timeQuotient r p (t,x)) (torusVolume d) :=
  Integrable.of_bound ((quotient_continuous hp.continuous r).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable _
    (ae_of_all _ fun x => timeQuotient_bound hp.bounded r (t,x))

omit [InnerProductSpace ℝ E] in
theorem averaged_work (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    (ha : SourceControl F a R) (hz : SourceControl F z S)
    (he : HeatBalance p a P τ T) (he' : HeatBalance q z Q σ T)
    {r : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hu : t + r ≤ T) :
    pair (fun y => timeQuotient r p y - timeQuotient r q y)
      (fun y => timeAverage r p y - timeAverage r q y) t =
      averagedWork p q a z P Q τ σ r t := by
  have hu' := (regular_test (hp.average hr) t).sub (regular_test (hq.average hr) t)
  have hd := (of_cell (he.slice hp ha hr ht hu)).sub (of_cell (he'.slice hq hz hr ht hu))
  have hi := hu'.value.weighted ((quotient_integrable hp r t).sub (quotient_integrable hq r t))
  have hj := hu'.value.weighted ((average_integrable ha.locally_integrable hr t).sub
    (average_integrable hz.locally_integrable hr t))
  have h := hu'.pair hd
  have heq (x : Cell d) :
      timeQuotient r p (t,x) - timeAverage r a (t,x) -
      (timeQuotient r q (t,x) - timeAverage r z (t,x)) =
      timeQuotient r p (t,x) - timeQuotient r q (t,x) -
      (timeAverage r a (t,x) - timeAverage r z (t,x)) := by ring
  simp_rw [heq,sub_mul (_ - _) (_ - _)] at h
  simp only [Pi.sub_apply] at hi hj
  rw [integral_sub hi hj] at h
  unfold averagedWork work pair coord
  linarith only [h]

end FlowEnergy

end JabinWang
