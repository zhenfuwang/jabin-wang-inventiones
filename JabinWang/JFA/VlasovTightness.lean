import JabinWang.JFA.TruncatedWeight
import JabinWang.JFA.PositionPower

/-!
# Tightness of both stages of the nonlinear approximation

The argument starts with a probability density alone. It uses no
initial phase moment and no lower bound on the Boltzmann entropy.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open Metric
open scoped Topology

def Tight {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] (m : Measure Y)
    (u : ℕ → ℝ → Y → ℝ) (T : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set Y, IsCompact K ∧
    ∀ n t, t ∈ Icc 0 T → (∫ y in Kᶜ, u n t y ∂m) ≤ ε

namespace PositionPower
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {d : ℕ} {M k h τ : ℝ}
    {dx dv : Measure V} [SigmaFinite dx] [dv.IsAddHaarMeasure]
    {D : Translations dx} (P : PositionPower D) {K : V → V → V} {p : Phase V → ℝ}

theorem single_estimate (dv : Measure V) [dv.IsAddHaarMeasure]
    (e : OrthonormalBasis (Fin d) ℝ V) (hK : BoundedForce K M)
    (hτ : 0 ≤ τ) (hh : 0 < h) (hle : h ≤ 1) :
    Lyapunov ((vlasov D dv e τ hK).rule h) h (P.weight 1)
      (kickRate 1 M τ d) (2*1) := by
  refine ⟨P.measurable_weight _,fun _ => (P.weight_pos _ _).le,?_,?_,
    kickRate_nonneg zero_le_one hK.nonneg hτ d,by positivity⟩
  · intro p hp y
    let A := vlasov D dv e τ hK
    exact kicked_power e zero_le_one hτ hh hle (P.proj y.1,y.2) (b := A.force p y) ()
      (A.bounded _ hp y ())
  · intro y
    exact P.stream_bound zero_le_one hh hle y.1 y.2

omit [SigmaFinite dx] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem weight_coercive (dv : Measure V) [SigmaFinite dv] {r : ℝ} (hr : 0 < r) :
    ∀ᵐ y ∂dx.prod dv, y ∈ (closedBall 0 (P.factor / r))ᶜ → 1 ≤ truncated r (P.weight 1) y := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.compare] with y hy
  intro he
  rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] at he
  have hn : ‖y‖ ≤ phaseRadius y := by
    rw [Prod.norm_def,phaseRadius]
    exact max_le (by nlinarith [sq_nonneg ‖y.2‖,sq_nonneg (‖y.1‖-1)])
      (by nlinarith [sq_nonneg ‖y.1‖,sq_nonneg (‖y.2‖-1)])
  have h1 := (div_lt_iff₀ hr).mp (he.trans_le (hn.trans (hy y.2)))
  rw [truncated,weight,phasePower,Real.rpow_one]
  refine le_min ?_ le_rfl
  apply le_of_mul_le_mul_right _ P.positive
  rw [one_mul,mul_right_comm,mul_comm r]
  nlinarith only [h1]

theorem tight (e : OrthonormalBasis (Fin d) ℝ V) (hK : BoundedForce K M)
    (hτ : 0 ≤ τ) (hp : Density (dx.prod dv) p) (T : ℝ) (P : PositionPower D) :
    Tight (dx.prod dv) (incoming (vlasov D dv e τ hK).rule hp) T ∧
      Tight (dx.prod dv) (outgoing (vlasov D dv e τ hK).rule hp) T := by
  let R := (vlasov D dv e τ hK).rule
  let C := kickRate 1 M τ d
  let L := Real.exp ((C+2*1)*T+C)
  have hpos := fun y => (P.weight_pos 1 y).le
  have hs : Tendsto (fun n => observe (dx.prod dv) p (truncated (mesh n) (P.weight 1)) * L)
      atTop (𝓝 0) := by
    simpa using (truncated_limit hp (P.measurable_weight 1) hpos).mul_const L
  have ht (ε : ℝ) (hε : 0 < ε) : ∃ S : Set (Phase V), IsCompact S ∧
      ∀ n t, t ∈ Icc 0 T →
        (∫ y in Sᶜ, incoming R hp n t y ∂dx.prod dv) ≤ ε ∧
        (∫ y in Sᶜ, outgoing R hp n t y ∂dx.prod dv) ≤ ε := by
    obtain ⟨u,hu⟩ := (hs.eventually (gt_mem_nhds hε)).exists
    let S := closedBall (0 : Phase V) (P.factor / mesh u)
    have hm := truncated_moment hp (P.measurable_weight 1) hpos (mesh_pos u).le
    have hn := truncated_nonneg (mesh_pos u).le hpos
    have hb := P.weight_coercive dv (mesh_pos u)
    have hS : MeasurableSet Sᶜ := measurableSet_closedBall.compl
    refine ⟨S,isCompact_closedBall _ _,fun n t h => ?_⟩
    have ha := (P.single_estimate dv e hK hτ (mesh_pos n) (mesh_le n)).truncate
      (mesh_pos n) (mesh_pos u).le
    obtain ⟨hx,hy⟩ := ha.uniform hp hm (mesh_pos n) (mesh_le n) h
    exact ⟨(tail_of_moment hS ((before_path R hp T n).density t h) hn hx hb).trans hu.le,
      (tail_of_moment hS ((after_path R hp T n).density t h) hn hy hb).trans hu.le⟩
  constructor
  · intro ε hε
    obtain ⟨S,hS,h⟩ := ht ε hε
    exact ⟨S,hS,fun n t hh => (h n t hh).1⟩
  intro ε hε
  obtain ⟨S,hS,h⟩ := ht ε hε
  exact ⟨S,hS,fun n t hh => (h n t hh).2⟩

end PositionPower


end
end JabinWang.JFA.Split
