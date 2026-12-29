import JabinWang.JFA.PeriodicPairing
import JabinWang.JFA.PeriodicOperator
import JabinWang.JFA.ObserveStep

/-!
# From the periodic cell equation to the covering-space equation

Test on the cell with a finite periodization. The time and spatial
derivatives and the velocity Laplacian commute with this sum, and
both endpoint pairings unfold with the same translates.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C : TorusCell V} {R τ T M : ℝ} {A : Finset V} {ψ : Point V → ℝ}
    {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
open Split

variable {q : ℝ → Phase V → ℝ} {b : ℝ → Phase V → V}

theorem integrable_operator (m : Measure (Phase V)) [IsLocallyFiniteMeasure m]
    (e : OrthonormalBasis (Fin d) ℝ V) (τ T : ℝ) (hc : Continuous (Function.uncurry q))
    (hm : Measurable (Function.uncurry b)) (hb : ∀ t z, ‖b t z‖ ≤ M)
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun w => q w.1 w.2 * kineticOp (single V) e (singleScore b) τ ψ w)
      (cylinder m T) := by
  haveI : IsLocallyFiniteMeasure (cylinder m T) := by unfold cylinder; infer_instance
  have hf := (flight_continuous (single V) hd).measurable
  have hg := collision_measurable (frame_single V) e τ hd
    (b := fun w : Point V => singleScore b w.1 w.2) (fun _ => hm) measurable_id
  have hu : Measurable (kineticOp (single V) e (singleScore b) τ ψ) := by
    rw [funext (operators (frame_single V) e (singleScore b) τ ψ)]
    exact hf.add hg
  obtain ⟨B,hB⟩ := flight_rate (single V) hd hs
  obtain ⟨D,_,hD⟩ := collision_rate (frame_single V) e M τ hd hs
  have ht : MemLp (kineticOp (single V) e (singleScore b) τ ψ) ⊤
      ((cylinder m T).restrict (tsupport ψ)) := by
    refine top_of_abs hu (C := B+D) fun w => ?_
    rw [operators (frame_single V)]
    exact (abs_add_le _ _).trans (add_le_add (hB.bound w)
      ((hD _ (fun _ => hb _ _)).bound _))
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).mp ?_
  · exact fun w hw => operator_support e τ b (right_ne_zero_of_mul hw)
  · exact (hc.locallyIntegrable.integrableOn_isCompact hs.isCompact).mul_of_top_left ht

theorem lift_equation (hp : C.Periodic (Function.uncurry q))
    (hc : Continuous (Function.uncurry q)) (hn : ∀ t z, 0 ≤ q t z)
    (hf : C.Periodic (Function.uncurry b)) (hm : Measurable (Function.uncurry b))
    (hb : ∀ t z, ‖b t z‖ ≤ M)
    (he : KineticPDE (single V) (C.phase dx dv) e q (singleScore b) τ T C.faces) :
    KineticPDE (single V) (dx.prod dv) e q (singleScore b) τ T := by
  intro ψ hd hs _ t ht
  obtain ⟨R,hr⟩ := hs.isCompact.exists_bound_of_continuousOn
    (show Continuous (fun w : Point V => w.2.1) from continuous_snd.fst).continuousOn
  obtain ⟨A,u⟩ := periods_exist C R
  have hd' := periodize_smooth A hd
  have hs' := periodize_compact A hs
  have h := he _ hd' hs' (u.glued hr) t ht
  rw [u.pairing_eq hp dx dv hc hn hd hs hr,u.pairing_eq hp dx dv hc hn hd hs hr] at h
  refine h.trans ?_
  have hu := funext (u.operator hf hd e τ)
  have hj := integrable_operator (C.phase dx dv) e τ t hc hm hb hd' hs'
  rw [hu] at hj ⊢
  exact u.flow_eq hp hc hn (integrable_operator (dx.prod dv) e τ t hc hm hb hd hs) hj
    fun w hw => hr w (operator_support e τ b hw)


end
end JabinWang.JFA.TorusCell
