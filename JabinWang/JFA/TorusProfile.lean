import JabinWang.JFA.TorusRepresentative

/-!
# A periodic sequence of smooth kinetic approximations

Spatial translations commute with inward time regularization. The
spacetime and trace estimates on the lift therefore give test profiles
for every particle count, with matching germs on all identified faces.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

omit [BorelSpace V] in
theorem cylinder_ac (C : TorusCell V) (T : ℝ) :
    cylinder (C.phase dx dv) T ≪ ambient (dx.prod dv) :=
  Measure.absolutelyContinuous_restrict.prod (C.phase_ac dx dv)

theorem profile_periodic {m : Measure (Point V)} [m.IsAddHaarMeasure]
    {f : Point V → ℝ} (hf : C.Periodic f) (hT : 0 < T) (j : ℕ) :
    C.Periodic (regularize m hT (timeZero T f) j) := by
  intro a ha w
  have hp : Function.Periodic (timeZero T f) (0,a,0) := by
    intro u
    simp only [timeZero,Prod.fst_add,add_zero,hf a ha u]
  have he : inward T j (w + (0,a,0)) = inward T j w + (0,a,0) := by
    simp [inward]
  rw [regularize,Function.comp_apply,he,periodic_smooth m (radius_pos hT j) hp _]
  rfl

namespace Strong
variable (h : C.Strong dx dv K e q X S σ T δ θ)
include h

theorem upper (hc : ContinuousTrace q T) : ∃ B, ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ B := by
  obtain ⟨B,_,hb⟩ := h.bounded
  exact ⟨B,hc.bound h.positive (hb.mono fun _ hw => hw.1)⟩

theorem profile (hK : BoundedForce K M) (hc : ContinuousTrace q T) :
    ∃ B Q D, Approximation (C.phase dx dv) e (meanDrift (C.phase dx dv) Prod.fst K q)
      q S σ T B Q D ∧ ∀ j, C.Periodic (Q j) := by
  obtain ⟨A,hA⟩ := h.distributional hK hc
  haveI : (dx.prod dv).IsAddHaarMeasure := by infer_instance
  haveI : (ambient (dx.prod dv)).IsAddHaarMeasure := by unfold ambient; infer_instance
  have H := hA.extend
  obtain ⟨B,hB,hb⟩ := H.residual_bound
  let f := timeZero T (Function.uncurry q)
  let G := timeZero T (velocityGradient q S)
  let m := ambient (dx.prod dv)
  have ht : ContinuousOn f (Icc 0 T ×ˢ univ) := hc.congr fun _ hw => timeZero_eq _ hw.1
  have hac : cylinder (C.phase dx dv) T ≪ m := C.cylinder_ac T
  refine ⟨B,regularize m H.positive f,regularize m H.positive G,⟨H.profile,H.nonneg.trans hB,
    fun j s hs z => (le_abs_self _).trans ((H.value_bound j (u := (s,z)) hs).trans hB),
    fun j s _ z => (H.gradient_bound j (s,z)).trans hB,fun j =>
      (cylinder_time _ T).mono fun u hu => hb j u hu,?_,?_⟩,profile_periodic h.periodic _⟩
  · intro s hs
    exact ae_of_all _ fun z => by
      simpa only [timeZero_eq _ (w := (s,z)) hs] using H.trace ht (u := (s,z)) hs
  · filter_upwards [cylinder_time (C.phase dx dv) T,hac.ae_le (H.limits ht)] with u hu hl
    have hq : f u = q u.1 u.2 := timeZero_eq _ hu
    have hG : G u = q u.1 u.2 • S u.1 u.2 := timeZero_eq _ hu
    exact ⟨hq ▸ H.trace ht hu,hG ▸ (hl hu).1,(hl hu).2⟩

end Strong

end
end JabinWang.JFA.TorusCell
