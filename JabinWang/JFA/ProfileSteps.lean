import JabinWang.JFA.LocalBounds

/-!
# Uniform bounds for the nonlinear Vlasov iteration
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
variable {D : Translations dx} {dx₀ : Measure V} {B C t : ℝ} {l : V → V}
    [SigmaFinite dx] [dx₀.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
    (u : Window M δ θ B T) (hm : dx.prod dv ≪ dx₀.prod dv)
    (hK : BoundedForce (convolutionForce l) M) (hl : CompatibleKernel D l)

include u hm hl

theorem Window.step (e : OrthonormalBasis (Fin d) ℝ V) (τ : ℝ) (hh : 0 < h) (ht : t ≤ T)
    (hp : Profile D dv (L * Real.exp ((B+1)*t)) A p)
    (he : EnergyBound (dx.prod dv) p (δ / Real.exp ((B+1)*t)) θ) :
    let R := (vlasov D dv e τ hK).rule h
    let f := advance (R.kick p hp.toDensity) p
    Profile D dv (L * Real.exp ((B+1)*t) * Real.exp (B*h)) A f ∧
    Profile D dv (L * Real.exp ((B+1)*(t+h))) A (R.stream.push f) ∧
    EnergyBound (dx.prod dv) (R.stream.push f) (δ / Real.exp ((B+1)*(t+h))) θ := by
  let r := kickLift e τ hm hh.le hp he hK hl u.rate (u.force ht)
  have hf := advance_profile r hp
  have hj := advance_energy r hp hm he (div_pos he.positive (Real.exp_pos (B*h)))
    (div_mul_cancel₀ _ (Real.exp_pos _).ne').le
  refine ⟨hf,?_,?_⟩
  · rw [grow_step]
    simpa only [mul_assoc] using (streamLift D dx₀ dv hh.le).profile hf
  · rw [grow_step,← div_div,← div_div]
    exact stream_energy hm hf hj hh.le (div_pos hj.positive (Real.exp_pos _))
      (div_mul_cancel₀ _ (Real.exp_pos _).ne').le

variable (hp : Profile D dv L A p) (he : EnergyBound (dx.prod dv) p δ θ)
include he

theorem Window.pre (e : OrthonormalBasis (Fin d) ℝ V) (τ : ℝ) (hh : 0 < h)
    (n : ℕ) (ht : node h n ≤ T) :
    let f := ((vlasov D dv e τ hK).rule h).pre hp.toDensity n
    Profile D dv (L * Real.exp ((B+1)*node h n)) A f ∧
    EnergyBound (dx.prod dv) f (δ / Real.exp ((B+1)*node h n)) θ := by
  induction n with
  | zero =>
    simp only [zero_node,mul_zero,Real.exp_zero,mul_one,div_one,Rule.pre_zero]
    exact ⟨hp,he⟩
  | succ n ih =>
    have ht' := (node_mono hh (Nat.le_succ n)).trans ht
    obtain ⟨hr,hg⟩ := ih ht'
    rw [node_succ]
    exact (u.step hm hK hl e τ hh ht' hr hg).2

theorem Window.grid (e : OrthonormalBasis (Fin d) ℝ V) (τ : ℝ) (n : ℕ) (ht : t ∈ Icc 0 T) :
    let R := (vlasov D dv e τ hK).rule
    let C := L * (2 * Real.exp B)
    Profile D dv C A (incoming R hp.toDensity n t) ∧
    Profile D dv C A (outgoing R hp.toDensity n t) ∧
    EnergyBound (dx.prod dv) (incoming R hp.toDensity n t) (δ/2) θ := by
  have hh := mesh_pos n
  have ht' := (in_cell hh ht.1).1.trans ht.2
  obtain ⟨hr,hg⟩ := u.pre hm hK hl hp he e τ hh _ ht'
  have hj := (u.step hm hK hl e τ hh ht' hr hg).1
  refine ⟨hr.mono (mul_le_mul_of_nonneg_left ((u.grow ht').trans
    (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp u.rate))) hp.positive),
    hj.mono ?_,hg.mono hr.toDensity hr.continuous (half_pos u.positive) (u.scale ht')⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (u.grow_post ht' (mesh_le n)) hp.positive


end
end JabinWang.JFA.Split
