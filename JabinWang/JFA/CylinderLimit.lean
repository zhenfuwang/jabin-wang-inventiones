import JabinWang.JFA.CompactPath

/-!
# Identifying the density in a weak space-time limit

Products of a time set and a spatial set determine all integrable
densities on the cylinder. This identifies an independently extracted
space-time limit with the measurable path chosen at each time.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal

variable {Y Z I : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {m : Measure Y} {T : ℝ}

theorem rectangle_unique {μ : Measure (Z × Y)} {f g : Z × Y → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ a : Set Z, MeasurableSet a → ∀ b : Set Y, MeasurableSet b →
      (∫ w in a ×ˢ b, f w ∂μ) = ∫ w in a ×ˢ b, g w ∂μ) :
    f =ᵐ[μ] g := by
  have hu : (∫ w, f w ∂μ) = ∫ w, g w ∂μ := by
    simpa using he univ MeasurableSet.univ univ MeasurableSet.univ
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf hg
  intro s hs hfinite
  clear hfinite
  induction s,hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hs
    exact he a ha b hb
  | compl s hs ih => rw [setIntegral_compl hs hf,setIntegral_compl hs hg,hu,ih]
  | iUnion s hd hs ih =>
    rw [integral_iUnion hs hd hf.integrableOn,integral_iUnion hs hd hg.integrableOn]
    exact tsum_congr ih

theorem uniform_integral {μ : Measure Z} [IsFiniteMeasure μ] {s : Set Z} {l : Filter I}
    {f : I → Z → ℝ} {g : Z → ℝ} (hs : ∀ᵐ z ∂μ, z ∈ s)
    (hf : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (h : TendstoUniformlyOn f g l s) :
    Tendsto (fun i => ∫ z, f i z ∂μ) l (𝓝 (∫ z, g z ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (μ.real univ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * μ.real univ < ε := by
    have h1 : δ * (μ.real univ+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with i hi
  rw [dist_comm,dist_eq_norm,← integral_sub hg (hf i)]
  exact lt_of_le_of_lt (norm_integral_le_of_norm_le_const (hs.mono fun z hz =>
    by simpa only [← dist_eq_norm] using (hi z hz).le)) hd

variable [SigmaFinite m]
    {q : ℝ → Y → ℝ} {u : ℕ → ℝ → Y → ℝ} {r : ℝ × Y → ℝ}

theorem weakUniform.rectangle (h : weakUniform m u q T)
    (hu : ∀ n, DensityPath m (u n) T) (hq : DensityPath m q T)
    (a : Set ℝ) {b : Set Y} (hb : MeasurableSet b) :
    Tendsto (fun n => ∫ w in a ×ˢ b, Function.uncurry (u n) w ∂cylinder m T)
      (refinement : Filter ℕ) (𝓝 (∫ w in a ×ˢ b, Function.uncurry q w ∂cylinder m T)) := by
  let M := (volume.restrict (Icc 0 T)).restrict a
  have hs : ∀ᵐ t ∂M, t ∈ Icc 0 T :=
    ae_mono Measure.restrict_le_self (ae_restrict_mem measurableSet_Icc)
  have hi {p} (hp : DensityPath m p T) :
      Integrable (fun t => ∫ y in b, p t y ∂m) M := by
    have hf : Integrable (Function.uncurry p) (M.prod (m.restrict b)) := by
      unfold M
      rw [Measure.prod_restrict]
      exact hp.integrable.integrableOn
    exact hf.integral_prod_left
  have he (p : Y → ℝ) : observe m p (b.indicator fun _ => 1) = ∫ y in b, p y ∂m := by
    rw [observe,← integral_indicator hb]
    exact integral_congr_ae (ae_of_all _ fun y => by by_cases hy : y ∈ b <;> simp [hy])
  have hw := h _ (indicator_top hb)
  simp_rw [he] at hw
  simp_rw [cylinder, fun n => setIntegral_prod _ ((hu n).integrable.integrableOn (s := a ×ˢ b)),
    setIntegral_prod _ (hq.integrable.integrableOn (s := a ×ˢ b))]
  exact uniform_integral hs (fun n => hi (hu n)) (hi hq) hw

theorem weakUniform.identify (h : weakUniform m u q T)
    (hu : ∀ n, DensityPath m (u n) T) (hq : DensityPath m q T)
    (hr : Integrable r (cylinder m T))
    (hw : Weak (cylinder m T) refinement (fun n => Function.uncurry (u n)) r) :
    r =ᵐ[cylinder m T] Function.uncurry q := by
  apply rectangle_unique hr hq.integrable
  exact fun a ha _ hb => tendsto_nhds_unique (hw.on_set (ha.prod hb)) (h.rectangle hu hq a hb)

end
end JabinWang.JFA.Split
