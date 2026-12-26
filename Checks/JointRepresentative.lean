import JabinWang.JointLiouville
import JabinWang.JointUniqueness

/-!
# A terminal change of the joint particle density
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter

/-- Replace the uniform flow at the terminal time by an arbitrary
probability density. The distributional equation still holds with zero
drift and diffusion. Its recovered trace is uniform, so it agrees with
the replacement exactly when that replacement is uniform. -/
example {N d : ℕ} {T : ℝ} (ht : 0 < T) {p : (Fin N → Cell d) → ℝ}
    (hpm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hmass : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    let ρ := fun s x => if s = T then p x else 1
    ρ T = p ∧ JointLiouvilleEquation ρ (fun _ _ => 0) 0 T ∧
      ∃ q, JointLimit ρ q T ∧ q T =ᵐ[m] (fun _ => 1) ∧
        (q T =ᵐ[m] ρ T ↔ p =ᵐ[m] (fun _ => 1)) := by
  intro m ρ
  have hT : ρ T = p := by simp [ρ]
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by simp [ae_iff]
  have hne' : ∀ᵐ s ∂volume.restrict (Icc 0 T), s ≠ T := ae_restrict_of_ae hne
  have hweak : JointLiouvilleEquation ρ (fun _ _ => 0) 0 T := by
    intro φ _
    refine ⟨intervalIntegrable_const, fun η _ _ => ?_⟩
    simp only [zero_mul, add_zero, intervalIntegral.integral_zero, neg_zero]
    apply intervalIntegral.integral_zero_ae
    filter_upwards [hne] with s hs
    simp [ρ, hs, ht.ne]
  refine ⟨hT, hweak, ?_⟩
  have hm : Measurable (Function.uncurry ρ) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (hpm.comp measurable_snd) measurable_const
  have hpos (s x) : 0 ≤ ρ s x := by
    unfold ρ
    split
    · exact hp x
    · exact zero_le_one
  have hunit : (∫ _x, (1 : ℝ) ∂m) = 1 := by
    rw [integral_const, measureReal_univ_eq_one, one_smul]
  have hmass' (s) (_ : s ∈ Icc 0 T) : (∫ x, ρ s x ∂m) = 1 := by
    by_cases hs : s = T
    · simpa only [hs, hT] using hmass
    · simpa only [ρ, if_neg hs] using hunit
  have he : UniformParticleEntropy ρ T := by
    refine ⟨0, ?_⟩
    filter_upwards [hne'] with s hs
    simp [ρ, hs]
  obtain ⟨q, hq, _, _⟩ := (hweak.balance ht hm hpos hmass').jointLimit ht hm hpos hmass' he
  have hu : JointLimit ρ (fun _ _ => 1) T := by
    refine ⟨measurable_const, fun _ _ => zero_le_one, fun _ _ => hunit, ?_⟩
    intro s _ φ _ _
    refine tendsto_const_nhds.congr' ?_
    have hfilter : traceFilter T s ≤ ae (volume.restrict (Icc 0 T)) := inf_le_right
    filter_upwards [hne'.filter_mono hfilter] with u hu
    simp only [ρ, if_neg hu]
  have hterminal := hq.unique hu ht T (right_mem_Icc.mpr ht.le)
  refine ⟨q, hq, hterminal, ?_⟩
  rw [hT]
  exact ⟨fun h => h.symm.trans hterminal, fun h => hterminal.trans h.symm⟩

end JabinWang.Checks
