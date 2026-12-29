import JabinWang.JFA.ProfileSteps
import JabinWang.JFA.VlasovCompact

/-!
# Deterministic polynomial growth and local compactness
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

variable (hp : Profile D dv L A p) (he : EnergyBound (dx.prod dv) p δ θ)
include he

theorem Window.pre_relative (P : PositionPower D) (e : OrthonormalBasis (Fin d) ℝ V)
    (hk : 0 ≤ k) (hc : 0 ≤ C) (hg : RelativeBound (dx.prod dv) p (P.weight k) C)
    (hh : 0 < h) (hle : h ≤ 1) (n : ℕ) (ht : node h n ≤ T) :
    RelativeBound (dx.prod dv) (((vlasov D dv e 0 hK).rule h).pre hp.toDensity n)
      (P.weight k) (C * Real.exp (powerRate k M B d * node h n)) := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    have ht' := (node_mono hh (Nat.le_succ n)).trans ht
    obtain ⟨hr,hi⟩ := u.pre hm hK hl hp he e 0 hh _ ht'
    let r := kickLift e 0 hm hh.le hr hi hK hl u.rate (u.force ht')
    have hj := advance_relative r hr hm (ih ht') (by positivity)
      (fun ω => back_kick_weight (e := e) P hk hh hle hr.toDensity hK ω)
    have hy := stream_relative hm (advance_profile r hr) P hk hh hle hj (by positivity)
    rw [node_succ,grow_power,Rule.pre_succ]
    simpa only [mul_assoc] using hy

theorem Window.incoming_relative (P : PositionPower D) (e : OrthonormalBasis (Fin d) ℝ V)
    (hk : 0 ≤ k) (hc : 0 ≤ C) (hg : RelativeBound (dx.prod dv) p (P.weight k) C)
    (n : ℕ) (ht : t ∈ Icc 0 T) :
    RelativeBound (dx.prod dv) (incoming (vlasov D dv e 0 hK).rule hp.toDensity n t)
      (P.weight k) (C * Real.exp (powerRate k M B d * T)) := by
  have ht' := (in_cell (mesh_pos n) ht.1).1.trans ht.2
  exact (u.pre_relative hm hK hl hp he P e hk hc hg (mesh_pos n) (mesh_le n) _ ht').mono
    (Rule.pre_density _ _ _) (fun y => (P.weight_pos k y).le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht' (powerRate_nonneg hk hK.nonneg u.rate d))) hc)

theorem Window.compact [IsLocallyFiniteMeasure dx] (P : PositionPower D)
    (hτ : 0 ≤ τ) {b : Boundary (Phase V)} (hi : b.Interior (dx.prod dv))
    (hw : Determines (dx.prod dv) D.reducePhase)
    (hs : Streaming (single V) b (vlasov D dv e τ hK).rule) :
    ∃ q, StrongPath (dx.prod dv) (vlasov D dv e τ hK).rule hp.toDensity D.reducePhase
        (L * (2 * Real.exp B)) A q T ∧
      KineticPDE (single V) (dx.prod dv) e q
        (singleScore (meanDrift (dx.prod dv) Prod.fst (convolutionForce l) q)) τ T b := by
  refine compact_vlasov P hK hp.toDensity hτ u.time.le hi hw hs fun n t ht => ?_
  have h := u.grid hm hK hl hp he e τ n ht
  exact ⟨h.1.toRegular,h.2.1.toRegular⟩


end
end JabinWang.JFA.Split
