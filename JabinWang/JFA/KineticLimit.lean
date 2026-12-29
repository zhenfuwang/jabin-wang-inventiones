import JabinWang.JFA.RateLimit

/-!
# The kinetic equation from the limits of the two intermediate laws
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
open JabinWang.Existence

variable {b : ℝ → Y → ι → V} [SigmaFinite m]

namespace Scheme

theorem rate_limit (dB : DriftLimit A hp b T) (hq : DensityPath m q T)
    (h1 : Weak (cylinder m T) refinement (fun n => Function.uncurry (incoming A.rule hp n))
      (Function.uncurry q))
    (h2 : Weak (cylinder m T) refinement (fun n => Function.uncurry (outgoing A.rule hp n))
      (Function.uncurry q)) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ s in Icc 0 T, A.totalRate hp ψ n s)
      (refinement : Filter ℕ) (𝓝 (∫ z, kineticOp X e b τ ψ z ∂flow m q T)) := by
  obtain ⟨a,ha,he⟩ := A.applied_error dB hd hs
  obtain ⟨D,_,hD⟩ := collision_rate A.frame e M τ hd hs
  obtain ⟨C,hC⟩ := flight_rate X hd hs
  let f := applied X e τ ψ b
  let F := fun n => applied X e τ ψ (A.fieldAt hp n)
  let g := flight X ψ
  have hf : Measurable f :=
    collision_measurable A.frame e τ hd dB.measurable measurable_id
  have hB (z : ℝ × Y) (hz : z.1 ∈ Icc 0 T) : |f z| ≤ D :=
    (hD _ (dB.bound _ hz z.2)).bound z
  have hF (n) : Measurable (F n) :=
    collision_measurable A.frame e τ hd (A.field_measurable hp n) measurable_id
  have hu (n) (z : ℝ × Y) : |F n z| ≤ D :=
    (hD _ (A.field_bound hp n z.1 z.2)).bound z
  have htop : MemLp g ⊤ (cylinder m T) :=
    top_of_abs (flight_continuous X hd).measurable hC.bound
  have hl := sampled_limit (before_path A.rule hp T) h1 hf hB hF (fun n z _ => hu n z) ha he
  have hr := h2 g htop
  have hi n := sampled_integral (before_path A.rule hp T n) (top_of_abs (hF n) (hu n))
  have hj n := sampled_integral (after_path A.rule hp T n) htop
  have hh (n) : (∫ s in Icc 0 T, A.totalRate hp ψ n s) =
      (∫ s in Icc 0 T, sampled m (incoming A.rule hp n) (F n) s) +
      ∫ z, Function.uncurry (outgoing A.rule hp n) z * g z ∂cylinder m T := by
    rw [← (hj n).2,← integral_add (hi n).1 (hj n).1]
    rfl
  have hk : (∫ z, kineticOp X e b τ ψ z ∂flow m q T) =
      (∫ z, Function.uncurry q z * f z ∂cylinder m T) +
      ∫ z, Function.uncurry q z * g z ∂cylinder m T := by
    have hf' : Integrable (fun z => Function.uncurry q z * f z) (cylinder m T) :=
      hq.integrable.mul_of_top_left (bounded_cylinder hf hB)
    have hg' : Integrable (fun z => Function.uncurry q z * g z) (cylinder m T) :=
      hq.integrable.mul_of_top_left htop
    rw [flow,density_integral hq.measurable hq.nonneg,← integral_add hf' hg']
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    change Function.uncurry q z * kineticOp X e b τ ψ z = _
    rw [operators A.frame,mul_add,add_comm]
    rfl
  simp_rw [hh,hk]
  exact hl.add hr

omit [SigmaFinite m] [FiniteDimensional ℝ V] [BorelSpace V] [FiniteDimensional ℝ Y] in
theorem value_limit (h : LimitPath A.rule hp q T) (hT : 0 ≤ T)
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun n => A.value hp ψ (mesh n) (cell (mesh n) T))
      (refinement : Filter ℕ) (𝓝 (pairing m q ψ T)) := by
  obtain ⟨C,hC⟩ := smooth_rate hd hs
  have hm (s : ℝ) : Measurable fun y => ψ (s,y) :=
    hd.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have ht := right_mem_Icc.mpr hT
  rw [pairing,laws, (h.path.density T ht).integral]
  apply (h.pre ht (fun y => ψ (T,y)) (top_of_abs (hm T) (C := C) fun _ => hC.bound _)).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun n => C * mesh n) ?_ ?_
  · intro n
    let s := node (mesh n) (cell (mesh n) T)
    have hp' := (A.rule (mesh n)).before_density hp (mesh n) T
    rw [dist_comm,Real.dist_eq]
    exact weighted_sub hp' (hm s) (hm T) (weighted_top hp' (hm T) (C := C) fun _ => hC.bound _)
      (ae_of_all _ fun y => (hC.time s T y).trans
        (mul_le_mul_of_nonneg_left (node_error (mesh_pos n) hT) hC.positive))
  · simpa using mesh_limit.const_mul C

theorem endpoint (u : Streaming X B A.rule) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (dB : DriftLimit A hp b T) (h : LimitPath A.rule hp q T)
    (h1 : Weak (cylinder m T) refinement (fun n => Function.uncurry (incoming A.rule hp n))
      (Function.uncurry q))
    (h2 : Weak (cylinder m T) refinement (fun n => Function.uncurry (outgoing A.rule hp n))
      (Function.uncurry q)) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hg : B.Glued ψ) :
    pairing m q ψ T - pairing m q ψ 0 = ∫ z, kineticOp X e b τ ψ z ∂flow m q T := by
  obtain ⟨C,hC,hc⟩ := A.increment_error hp u hτ hd hs hg
  obtain ⟨D,hD,hb⟩ := A.rate_bound hp hd hs
  have hl := (A.value_limit h hT hd hs).sub_const (pairing m q ψ 0)
  have hr := A.rate_limit dB h.path h1 h2 hd hs
  refine tendsto_nhds_unique (hl.congr_dist ?_) hr
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => C * Real.sqrt (mesh n) * T + D * mesh n) ?_ ?_
  · intro n
    have hz : pairing m q ψ 0 = A.value hp ψ (mesh n) 0 := by
      rw [pairing,laws,h.initial,hp.integral,value,Rule.pre_zero,zero_node]
      rfl
    rw [Real.dist_eq,hz]
    exact prefix_error (mesh_pos n) hT hC hD (A.rate_finite hp hd hs T n)
      (fun _ => hb _ _ _) fun s hs' =>
        hc _ (mesh_pos n) (mesh_le n) _ s (node_error (mesh_pos n) hs')
  · simpa using ((root_mesh_limit.const_mul C).mul_const T).add (mesh_limit.const_mul D)

theorem equation (u : Streaming X B A.rule) (hτ : 0 ≤ τ)
    (dB : DriftLimit A hp b T) (h : LimitPath A.rule hp q T)
    (hw : ∀ t ∈ Icc 0 T,
      Weak (cylinder m t) refinement (fun n => Function.uncurry (incoming A.rule hp n))
        (Function.uncurry q) ∧
      Weak (cylinder m t) refinement (fun n => Function.uncurry (outgoing A.rule hp n))
        (Function.uncurry q)) :
    KineticPDE X m e q b τ T B := by
  intro ψ hd hs hg t ht
  exact A.endpoint u hτ ht.1 (dB.restrict _ ht.2) (h.restrict ht.2)
    (hw t ht).1 (hw t ht).2 hd hs hg

end Scheme


end
end JabinWang.JFA.Split
