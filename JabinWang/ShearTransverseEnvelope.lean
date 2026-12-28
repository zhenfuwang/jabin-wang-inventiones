import JabinWang.ShearTransverseSource

/-!
# Diffusion and transport bounds for an observed generator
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

theorem slope_continuous (hu : PeriodicTest u) : Continuous (Green.slope u) :=
  continuous_finset_sum _ fun j _ => (hu.partial j).1.continuous.abs

theorem lower_continuous (σ A : ℝ) (hu : PeriodicTest u) : Continuous (lower σ A u) :=
  (continuous_const.mul (lap_continuous hu.1).neg).sub
    (continuous_const.mul (slope_continuous hu))

theorem upper_continuous (σ A : ℝ) (hu : PeriodicTest u) : Continuous (upper σ A u) :=
  (continuous_const.mul (lap_continuous hu.1).abs).add
    (continuous_const.mul ((slope_continuous hu).add hu.1.continuous))

theorem observed_absolute (hF : TransverseField F e A) (hk : TransverseKernel κ K B)
    (σ : ℝ) (hT : 0 < T) (i : Fin N) (hu : ∀ y, 0 ≤ u y)
    (ρ : ℝ → State N m → ℝ) :
    ∀ᵐ z ∂particleLaw (base N m) ρ T,
      let y := readSite i z
      let v := observedGenerator e F K σ i u z
      lower σ (A+B+T⁻¹) u y ≤ -v ∧ |v| + T⁻¹ * u y ≤ upper |σ| (A+B+T⁻¹) u y := by
  filter_upwards [observed_error hF hk σ i u ρ T] with z hz
  intro y v
  change |v - σ * lap u y| ≤ (A+B) * Green.slope u y at hz
  have hc := mul_nonneg (inv_pos.mpr hT).le (Green.slope_nonneg u y)
  constructor
  · unfold lower
    linarith only [hc,(abs_le.mp hz).2]
  have he : |v| ≤ (A+B) * Green.slope u y + |σ| * |lap u y| := by
    have hab := abs_add_le (v - σ * lap u y) (σ * lap u y)
    rw [sub_add_cancel,abs_mul] at hab
    exact hab.trans (add_le_add hz le_rfl)
  unfold upper
  linarith only [he,hc,mul_nonneg (add_nonneg hF.nonneg hk.nonneg) (hu y)]

theorem observed_envelope (hF : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hσ : 0 ≤ σ) (hT : 0 < T) (i : Fin N) (hu : ∀ y, 0 ≤ u y)
    (ρ : ℝ → State N m → ℝ) :
    ∀ᵐ z ∂particleLaw (base N m) ρ T,
      let y := readSite i z
      let v := observedGenerator e F K σ i u z
      lower σ (A+B+T⁻¹) u y ≤ -v ∧ |v| + T⁻¹ * u y ≤ upper σ (A+B+T⁻¹) u y := by
  simpa only [abs_of_nonneg hσ] using observed_absolute hF hk σ hT i hu ρ

end Shear

end

end JabinWang
