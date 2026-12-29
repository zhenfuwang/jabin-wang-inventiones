import JabinWang.JFA.TorusTail
import JabinWang.JFA.Theorem2

/-!
# Periodic moments of every positive order

Apply the moment test with the position set to zero. This gives a
test that agrees on opposite faces and still sees all velocity kicks.
The bounded position part of the initial and final moments costs only
a fixed factor depending on the choice of cell.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

variable {N : ℕ} {k R τ : ℝ} {p : ℝ → (Fin N → Phase V) → ℝ}
  {U : ℝ → (Fin N → Phase V) → Fin N → V}

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem momentView (C : TorusCell V) (N : ℕ) :
    MomentView (particles N V) (C.jointFaces N) (freeze V) := by
  refine ⟨fun v => rfl,fun z => rfl,?_,?_⟩
  · intro z b
    change inner ℝ (0:V) (0:V) = inner ℝ (0:V) z.2
    simp
  · intro φ i x y h t
    refine Eventually.of_forall fun w => ?_
    change φ (w.1+0,0,(w.2 i).2 + ((y i).2 - (x i).2)) = φ (w.1,0,(w.2 i).2)
    rw [(h i).2.2.2,sub_self,add_zero,add_zero]

def sizeFactor (C : TorusCell V) (k : ℝ) := 1 + C.size ^ (2*k)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem sizeFactor_pos (C : TorusCell V) (k : ℝ) : 0 < C.sizeFactor k := by
  unfold sizeFactor
  have := C.size_pos
  positivity

def velocityMoment (k : ℝ) (z : Fin N → Phase V) := particleMoment k (freeze V ∘ z)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem velocityMoment_le (hk : 0 ≤ k) (z : Fin N → Phase V) :
    velocityMoment k z ≤ particleMoment k z := by
  unfold velocityMoment particleMoment
  refine Finset.sum_le_sum fun i _ => ?_
  unfold phaseMoment
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  change ‖(0:V)‖ ^ (2*k) ≤ ‖(z i).1‖ ^ (2*k)
  rw [norm_zero]
  exact Real.rpow_le_rpow (by norm_num) (norm_nonneg _) (by positivity)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem velocityMoment_ge (hk : 0 ≤ k) {z : Fin N → Phase V} (hz : ∀ i, z i ∈ C.strip) :
    particleMoment k z ≤ C.sizeFactor k * velocityMoment k z := by
  unfold velocityMoment particleMoment sizeFactor
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb := Real.rpow_le_rpow (norm_nonneg _) (C.bounded (C.region_closed (hz i).1)).le
    (show 0 ≤ 2*k by positivity)
  have hu : 1 ≤ phaseMoment k (freeze V (z i)) :=
    (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  have hs := C.size_pos
  have he := hb.trans (le_mul_of_one_le_right (by positivity) hu)
  change 1 + ‖(z i).1‖ ^ (2*k) + ‖(z i).2‖ ^ (2*k) ≤
    (1 + C.size ^ (2*k)) * phaseMoment k (freeze V (z i))
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add le_rfl he)
  change _ ≤ (1 + ‖(0:V)‖ ^ (2*k) + ‖(z i).2‖ ^ (2*k)) + _
  linarith [Real.rpow_nonneg (norm_nonneg (0:V)) (2*k)]

theorem velocityMoment_measurable (N : ℕ) (hk : 0 ≤ k) :
    Measurable (velocityMoment (V := V) (N := N) k) :=
  (particleMoment_measurable _ hk).comp (measurable_pi_lambda _ fun i =>
    (freeze V).continuous.measurable.comp (measurable_pi_apply i))

theorem LiouvilleData.velocity (h : C.LiouvilleData dx dv K e p U τ T)
    (hn : 0 < N) (hK : BoundedForce K M) (hk : 0 ≤ k) (hτ : τ ∈ Icc 0 R)
    (hi : Integrable (velocityMoment k) (laws (iid (C.phase dx dv) N) p 0))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (velocityMoment k) (laws (iid (C.phase dx dv) N) p t) ∧
    (∫ y, velocityMoment k y ∂laws (iid (C.phase dx dv) N) p t) ≤
      momentFactor d k M R T * ∫ y, velocityMoment k y ∂laws (iid (C.phase dx dv) N) p 0 := by
  have hu := (h.weak hK (ht.1.trans ht.2) hn).moments_on (C.momentView N) e hk hK.nonneg hτ
    (fun s _ z i => hK.particleDrift_le Prod.fst hn s z i) ht
  rw [show siteSum (particles N V).site (phaseMoment k ∘ freeze V) = velocityMoment k from rfl] at hu
  exact hu hi

theorem LiouvilleData.moment (h : C.LiouvilleData dx dv K e p U τ T)
    (hn : 0 < N) (hK : BoundedForce K M) (hk : 0 ≤ k) (hτ : τ ∈ Icc 0 R)
    (hi : Integrable (particleMoment k) (laws (iid (C.phase dx dv) N) p 0))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleMoment k) (laws (iid (C.phase dx dv) N) p t) ∧
    (∫ y, particleMoment k y ∂laws (iid (C.phase dx dv) N) p t) ≤
      C.sizeFactor k * momentFactor d k M R T *
        ∫ y, particleMoment k y ∂laws (iid (C.phase dx dv) N) p 0 := by
  have hv : Integrable (velocityMoment k) (laws (iid (C.phase dx dv) N) p 0) := by
    refine hi.mono' (velocityMoment_measurable _ hk).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ velocityMoment k z from particleMoment_nonneg k _)]
    exact velocityMoment_le hk z
  have hh := integral_mono hv hi (velocityMoment_le hk)
  obtain ⟨hj,hj'⟩ := h.velocity hn hK hk hτ hv ht
  have hb : ∀ᵐ z ∂laws (iid (C.phase dx dv) N) p t,
      particleMoment k z ≤ C.sizeFactor k * velocityMoment k z := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    rw [C.joint_eq]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => C.strip_open.measurableSet))]
      with z hz
    exact velocityMoment_ge hk fun i => hz i (mem_univ _)
  have hu : Integrable (particleMoment k) (laws (iid (C.phase dx dv) N) p t) := by
    refine (hj.const_mul (C.sizeFactor k)).mono' (particleMoment_measurable _ hk).aestronglyMeasurable
      (hb.mono fun z hz => ?_)
    rwa [Real.norm_of_nonneg (particleMoment_nonneg k z)]
  refine ⟨hu,(integral_mono_ae hu (hj.const_mul _) hb).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hj'.trans (mul_le_mul_of_nonneg_left hh
    (momentFactor_pos _ _ _ _ _).le)) (C.sizeFactor_pos k).le

end
end JabinWang.JFA.TorusCell
