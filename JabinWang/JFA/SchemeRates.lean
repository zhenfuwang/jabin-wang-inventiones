import JabinWang.JFA.ObserveStep

/-!
# Test increments for one time slab

The velocity part uses the incoming density. The streaming part uses
the outgoing one. The resulting error is uniform in the whole slab.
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

namespace Scheme

def velocityRate (ψ : ℝ × Y → ℝ) (p : Y → ℝ) (t : ℝ) :=
  observe m p (fun y => collision X e τ ψ (A.force p y) (t,y))

def rate (hp : Density m p) (ψ : ℝ × Y → ℝ) (h : ℝ) (k : ℕ) (t : ℝ) :=
  A.velocityRate ψ ((A.rule h).pre hp k) t +
    observe m ((A.rule h).post hp k) (fun y => flight X ψ (t,y))

omit [FiniteDimensional ℝ V] [BorelSpace V] [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem rate_bound (hp : Density m p) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h k t, |A.rate hp ψ h k t| ≤ C := by
  obtain ⟨D,hd',hD⟩ := collision_rate A.frame e M τ hd hs
  obtain ⟨L,hL⟩ := flight_rate X hd hs
  refine ⟨D+L,add_nonneg hd' hL.positive,fun h k t => ?_⟩
  have hi := (A.rule h).pre_density hp k
  exact (abs_add_le _ _).trans (add_le_add
    (observe_bound hi fun y => (hD _ (A.bounded _ hi y)).bound (t,y))
    (observe_bound ((A.rule h).post_density hp k) fun y => hL.bound (t,y)))

theorem velocity_step (hτ : 0 ≤ τ) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s t : ℝ, |s-t| ≤ h →
      ∀ p (hp : Density m p),
      |observe m (advance ((A.rule h).kick p hp) p) (fun y => ψ (s,y)) -
        observe m p (fun y => ψ (s,y)) - h * A.velocityRate ψ p t| ≤ C * h * Real.sqrt h := by
  obtain ⟨C,hC,hv⟩ := collision_error A.frame e M hτ hd hs
  obtain ⟨D,hD,hr⟩ := collision_rate A.frame e M τ hd hs
  obtain ⟨L,hL⟩ := smooth_rate hd hs
  refine ⟨C+D,by positivity,fun h hh hl s t ht p hp => ?_⟩
  have hm : Measurable fun y => ψ (s,y) :=
    hd.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  let S := (A.rule h).kick p hp
  have hu : Measurable (fun y => 𝔼 σ, ψ (s,(S σ).fwd y)) :=
    measurable_avg (f := fun σ y => ψ (s,(S σ).fwd y)) (fun σ => hm.comp (S σ).mp.measurable)
  have hj := collision_measurable A.frame e τ hd (A.measurable p hp)
    ((measurable_const (a := t)).prodMk measurable_id)
  rw [observe_advance S hp hm (C := L) (fun _ => hL.bound _)]
  refine observe_error hp hu hm (A := L) (fun _ => hL.bound _) hj
    (D := D) (fun y => (hr _ (A.bounded p hp y)).bound _) (ae_of_all _ fun y => ?_)
  change |(𝔼 σ, ψ (s,((A.rule h).kick p hp σ).fwd y)) - ψ (s,y) -
    h * collision X e τ ψ (A.force p y) (t,y)| ≤ _
  simp_rw [A.shift]
  let f := collision X e τ ψ (A.force p y)
  have hv' := hv h hh hl s y _ (A.bounded p hp y)
  have he (a : ℝ) : a - h*f (t,y) = (a - h*f (s,y)) + h*(f (s,y) - f (t,y)) := by ring
  rw [he,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add hv' ?_)
  rw [abs_mul,abs_of_pos hh,mul_comm D h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((hr _ (A.bounded p hp y)).time s t y).trans
    (mul_le_mul_of_nonneg_left (ht.trans (small_step hh hl)) hD)) hh.le

def value (hp : Density m p) (ψ : ℝ × Y → ℝ) (h : ℝ) (k : ℕ) :=
  observe m ((A.rule h).pre hp k) (fun y => ψ (node h k,y))

theorem increment_error (hp : Density m p) (u : Streaming X B A.rule)
    (hτ : 0 ≤ τ) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hg : B.Glued ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k t, |node h k - t| ≤ h →
      |A.value hp ψ h (k+1) - A.value hp ψ h k - h * A.rate hp ψ h k t| ≤
        C * h * Real.sqrt h := by
  obtain ⟨U,hU,hu⟩ := A.velocity_step hτ hd hs
  obtain ⟨V,hV,hv⟩ := u.observe_error hd hs hg
  refine ⟨U+V,by positivity,fun h hh hl k t ht => ?_⟩
  have ha := hu h hh hl _ _ ht _ ((A.rule h).pre_density hp k)
  have hb := hv h hh hl _ _ ht _ ((A.rule h).post_density hp k)
  unfold value rate
  rw [node_succ,Rule.pre_succ,add_mul,add_mul]
  refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add ha hb))
  apply le_of_eq
  congr 1
  simp only [Rule.post,Rule.shifts]
  ring

end Scheme


end
end JabinWang.JFA.Split
