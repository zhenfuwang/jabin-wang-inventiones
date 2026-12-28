import JabinWang.ShearPlanarPeak
import JabinWang.ShearSmallSeries
import JabinWang.FormBound

/-!
# A single integrable speed violating every quadratic form bound
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}


variable {a b δ r L : ℝ}

open EntropyTests

theorem peak_weight (ha : 0 < a) (B : ℝ) :
    ∃ v : Cell 2 → ℝ, PeriodicTest v ∧ (∀ x, 0 ≤ v x) ∧
      (∫ x, v x ∂torusVolume 2) = a ∧
      ∃ u : Cell 2 → ℝ, PeriodicTest u ∧ B * EnergyTest.cost u <
        ∫ x, v x * u x ^ 2 ∂torusVolume 2 := by
  obtain ⟨u,hu,he⟩ := planar_peak (B/a)
  have ht := kernel_limit (by decide : 1 < 2) (EnergyTest.square_test hu)
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds he)).exists
  have hv := kernel_test 2 n
  refine ⟨fun x => a * kernel n x,⟨contDiff_const.mul hv.1,fun z x =>
    congrArg (a * ·) (hv.2 z x)⟩,fun _ => mul_nonneg ha.le
      (kernel_nonneg (by decide) _ _),?_,u,hu,?_⟩
  · rw [integral_const_mul,kernel_mass (by decide),mul_one]
  simp_rw [mul_assoc,integral_const_mul]
  rw [div_mul_eq_mul_div,div_lt_iff₀ ha,mul_comm _ a] at hn
  exact hn

/-- A nonnegative periodic L¹ speed on the plane need not satisfy any
quadratic form bound. Its total mass can be chosen arbitrarily small. -/
theorem planar_nonform (ha : 0 < a) :
    ∃ g : Cell 2 → ℝ, Speed g ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, g x ∂torusVolume 2) ≤ a ∧ ¬ FormMultiplier g := by
  choose v hv hn he hw using fun n : ℕ => peak_weight (share_pos ha n) (n:ℝ)
  obtain ⟨g,hg,h₀,hi,hd⟩ := small_series ha v hv hn (fun n => (he n).le)
  refine ⟨g,hg,h₀,hi,?_⟩
  rintro ⟨C,hC⟩
  obtain ⟨n,hn⟩ := exists_nat_gt C
  obtain ⟨u,hu,h⟩ := hw n
  apply h.not_ge
  refine (integral_mono_ae ((EnergyTest.square_test hu).integrable_mul_right (hv n).integrable)
    ((EnergyTest.square_test hu).integrable_mul_right hg.integrable.abs) ?_).trans
      ((hC.test _ hu).trans (mul_le_mul_of_nonneg_right hn.le (EnergyTest.cost_nonneg _)))
  filter_upwards [hd n] with x hx
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (sq_nonneg _)

end Shear

end

end JabinWang
