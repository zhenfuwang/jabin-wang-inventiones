import JabinWang.InviscidConvergence

/-!
# Passage to the limit in integrated empirical rates

The time derivative and the lower order terms have integrable
majorants. The heat operator only needs convergence of its integral.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset Filter
open scoped Topology

section Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : ℕ → X → ℝ}
  {a b : X → ℝ}

structure IntegralLimit (μ : Measure X) (u : ℕ → X → ℝ) (a : X → ℝ) : Prop where
  seq : ∀ n, Integrable (u n) μ
  limit : Integrable a μ
  tendsto : Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, a x ∂μ))

theorem IntegralLimit.add (h : IntegralLimit μ u a) (k : IntegralLimit μ v b) :
    IntegralLimit μ (fun n x => u n x + v n x) (fun x => a x + b x) := by
  refine ⟨fun n => (h.seq n).add (k.seq n), h.limit.add k.limit, ?_⟩
  simp only [integral_add (h.seq _) (k.seq _), integral_add h.limit k.limit]
  exact h.tendsto.add k.tendsto

theorem IntegralLimit.const (h : Integrable a μ) : IntegralLimit μ (fun _ => a) a :=
  ⟨fun _ => h, h, tendsto_const_nhds⟩

theorem IntegralLimit.sum {ι : Type*} [Fintype ι] {U : ι → ℕ → X → ℝ} {A : ι → X → ℝ}
    (h : ∀ i, IntegralLimit μ (U i) (A i)) :
    IntegralLimit μ (fun n x => ∑ i, U i n x) (fun x => ∑ i, A i x) := by
  have hu (n : ℕ) (i : ι) (_ : i ∈ Finset.univ) := (h i).seq n
  have ha (i : ι) (_ : i ∈ Finset.univ) := (h i).limit
  refine ⟨fun n => integrable_finset_sum _ (hu n), integrable_finset_sum _ ha, ?_⟩
  simp only [integral_finset_sum univ (hu _), integral_finset_sum univ ha]
  exact tendsto_finset_sum univ fun i _ => (h i).tendsto

theorem IntegralLimit.dominated (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hb : Integrable b μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ b x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (a x))) :
    IntegralLimit μ u a := by
  refine ⟨fun n => hb.mono' (hu n) (hbound n), ?_,
    tendsto_integral_of_dominated_convergence b hu hb hbound ht⟩
  refine hb.mono' (aestronglyMeasurable_of_tendsto_ae _ hu ht) ?_
  filter_upwards [ht, ae_all_iff.mpr hbound] with x hx h
  exact le_of_tendsto hx.norm (Eventually.of_forall h)

end Integral

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {s t : ℝ}
  {U : ℕ → ℝ × Cell d → ℝ} {a : ℝ × Cell d → ℝ}

theorem IntegralLimit.moving {μ : Measure (ℝ × (Fin N → Cell d))}
    (h : ∀ i, IntegralLimit μ (fun n => U n ∘ timePosition i) (a ∘ timePosition i)) :
    IntegralLimit μ (fun n => movingSum N (U n)) (movingSum N a) :=
  IntegralLimit.sum (U := fun i n => U n ∘ timePosition i) (A := fun i => a ∘ timePosition i) h

theorem prefix_time (ρ : ℝ → (Fin N → Cell d) → ℝ) (hs : s ≤ t) :
    ∀ᵐ z ∂particleLaw (jointVolume N d) ρ s, z.1 ∈ Icc 0 t :=
  (particleLaw_time _ _ _).mono fun _ hz => Icc_subset_Icc_right hs hz

theorem timePosition_measurable (i : Fin N) :
    Measurable (timePosition (X := Cell d) i) :=
  measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)

theorem bounded_moving_limit (hp : ProbabilityData ρ t) (hs : s ∈ Icc 0 t)
    (hm : ∀ n, Measurable (U n)) {C : ℝ} (hb : ∀ n z, z.1 ∈ Icc 0 t → ‖U n z‖ ≤ C)
    (ht : ∀ᵐ z ∂cellSlab d t, Tendsto (fun n => U n z) atTop (𝓝 (a z))) :
    IntegralLimit (particleLaw (jointVolume N d) ρ s)
      (fun n => movingSum N (U n)) (movingSum N a) := by
  letI := hp.spacetime_finite hs.2
  refine IntegralLimit.moving fun i => IntegralLimit.dominated
    (fun n => ((hm n).comp (timePosition_measurable i)).aestronglyMeasurable)
    (integrable_const C) (fun n => (prefix_time ρ hs.2).mono fun z hz => hb n _ hz) ?_
  exact (particleLaw_ae_cell ρ hs ht).mono fun _ hz => hz i

end JabinWang.Inviscid
