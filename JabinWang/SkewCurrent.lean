import JabinWang.SkewRepresentative
import JabinWang.ExistenceConfiguration
import JabinWang.CompactEntropy
import JabinWang.PrefixRate

/-!
# The additional external current on the full configuration
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

/-- The transpose sign is built into the pairing. Integrating a row
divergence by parts yields ∇ρ · A∇φ since A is skew. -/
def rotated (A : Potential d) (φ : SpaceTime N d → ℝ) (i : Fin N) (j : Fin d)
    (z : SpaceTime N d) : ℝ :=
  ∑ k, A.coeff j k (z.2 i) * dx i k φ z

def entry (A : Potential d) (w : Fin N → SpaceTime N d → E) (e : Fin d → E)
    (φ : SpaceTime N d → ℝ) (i : Fin N) (j : Fin d) (z : SpaceTime N d) :=
  ⟪w i z,e j⟫ * rotated A φ i j z

def current (A : Potential d) (w : Fin N → SpaceTime N d → E) (e : Fin d → E)
    (φ : SpaceTime N d → ℝ) (T : ℝ) :=
  ∑ i, ∑ j, ∫ z, entry A w e φ i j z ∂region N d T

def currentRate (A : Potential d) (w : Fin N → SpaceTime N d → E) (e : Fin d → E)
    (φ : SpaceTime N d → ℝ) (s : ℝ) :=
  ∑ i, ∑ j, ∫ x, entry A w e φ i j (s,x) ∂base N d

theorem coeff_top (A : Potential d) (T : ℝ) (i : Fin N) (j k : Fin d) :
    MemLp (fun z : SpaceTime N d => A.coeff j k (z.2 i)) ∞ (region N d T) :=
  memLp_top_of_bound ((A.measurable j k).comp
    ((measurable_pi_apply i).comp measurable_snd)).aestronglyMeasurable
      A.size (ae_of_all _ fun z => A.bound j k (z.2 i))

theorem rotated_top (A : Potential d) (T : ℝ)
    (hφ : MovingConfiguration φ) (i : Fin N) (j : Fin d) :
    MemLp (rotated A φ i j) ∞ (region N d T) :=
  memLp_finset_sum _ fun k _ =>
    (moving_top T (dx_moving hφ i k)).mul' (coeff_top A T i j k)

theorem entry_integrable (A : Potential d) (hq : GradientSlab q w e T)
    (hφ : MovingConfiguration φ) (i : Fin N) (j : Fin d) :
    Integrable (entry A w e φ i j) (region N d T) :=
  ((hq.data i).gradient.inner_const (e j)).mul_of_top_left (rotated_top A T hφ i j)

theorem current_integral (A : Potential d) (hq : GradientSlab q w e T)
    (hT : 0 ≤ T) (hφ : MovingConfiguration φ) :
    IntervalIntegrable (currentRate A w e φ) volume 0 T ∧
      current A w e φ T = ∫ s in (0 : ℝ)..T, currentRate A w e φ s := by
  have hi := entry_integrable A hq hφ
  have hu (i j) := (hi i j).integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT,intervalIntegral.integral_of_le hT]
  have hj (i : Fin N) (_ : i ∈ univ) := integrable_finset_sum univ fun j _ => hu i j
  refine ⟨integrable_finset_sum univ hj,?_⟩
  unfold current currentRate
  rw [integral_finset_sum univ hj]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum univ fun j _ => hu i j]
  exact sum_congr rfl fun j _ => integral_prod _ (hi i j)

theorem currentRate_mul (A : Potential d) (w : Fin N → SpaceTime N d → E) (e : Fin d → E)
    (hφ : MovingConfiguration φ) (η : ℝ → ℝ) (s : ℝ) :
    currentRate A w e (fun z => φ z * η z.1) s = currentRate A w e φ s * η s := by
  simp only [currentRate,entry,rotated,dx,jointPartial_mul_const (hφ.slice s),← mul_assoc,
    ← sum_mul,integral_mul_const]

end Skew

end

end JabinWang
