import JabinWang.ExistenceInvariance
import JabinWang.ExistenceEquivariance
import JabinWang.ExistenceAverage
import JabinWang.ExistenceEvolution

/-!
# Existence with exchangeable initial data

The symmetric test is averaged before taking its exponential. Its witness is admissible for the original test because the trial density and derivative coordinates transform together under relabeling.
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Test.average_witness_fixed (u : Test N d T) (h : TimeWeight T) (e : Perm N) :
    Fixed (u.average.witness h).toState e := by
  have hp (z) : u.average.profile h (shuffle d e z) = u.average.profile h z := by
    unfold profile
    rw [u.average_fixed]
    rfl
  refine ⟨hp, ?_⟩
  intro i j z
  have he : (fun x => u.average.profile h (z.1,x ∘ e)) =
      fun x => u.average.profile h (z.1,x) := funext fun x => hp (z.1,x)
  have hh := (u.average.profile_joint h z.1).project_partial e.toEmbedding i j z.2
  change jointPartial (e i) j (fun x => u.average.profile h (z.1,x ∘ e)) z.2 =
    jointPartial i j (fun x => u.average.profile h (z.1,x)) (z.2 ∘ e) at hh
  rw [he] at hh
  exact hh

theorem domain_inter {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D G : State μ J → Prop} (h : Domain D) (k : Domain G) :
    Domain (fun v => D v ∧ G v) := by
  constructor
  · intro u v hu hv a b ha hb he
    exact ⟨h.mix u v hu.1 hv.1 ha hb he, k.mix u v hu.2 hv.2 ha hb he⟩
  intro l hl q hc he
  exact ⟨h.closed hc (he.mono fun _ hx => hx.1), k.closed hc (he.mono fun _ hx => hx.2)⟩

namespace System
variable (L : System d E)
  (P : Initial N d)

theorem symmetric_balance (hT : 0 ≤ T) (hp : ExchangeableDensity (torusVolume d) P.p) :
    Balance P.S (L.production N T) (fun v => Gradient v ∧ Invariant v) (L.residual P) := by
  have h := L.balance P hT
  refine ⟨hT, domain_inter h.domain (invariant_domain N d T), h.observable, h.add,
    h.mul, h.mass, ?_⟩
  intro u w
  let v := u.average.witness w
  have hf (e : Perm N) : Fixed v.toState e := u.average_witness_fixed w e
  refine ⟨v, ⟨u.average.witness_gradient w,
    invariant_of_fixed (fun e => (hf e).1)⟩, ?_⟩
  have he := L.residual_average P u v.toState (fun e => L.residual_relabel (hf e) P hp u)
  rw [← he]
  exact L.single P u.average w hT

theorem exists_symmetric_evolution (hT : 0 ≤ T) (hp : ExchangeableDensity (torusVolume d) P.p) :
    ∃ v : Population N d T, L.Evolution P T v ∧ ExchangeableOn (density P v) T := by
  obtain ⟨v,hf,⟨hg,hi⟩,hr,he⟩ := (L.symmetric_balance P hT hp).exists_solution
  exact ⟨v, ⟨hf,hg,hr,L.mass_ae P hT hr,he⟩,hi.exchangeable P⟩

end System

end JabinWang.Existence
