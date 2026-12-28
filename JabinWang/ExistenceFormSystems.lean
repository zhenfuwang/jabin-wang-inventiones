import JabinWang.ExistenceDriftLimit
import JabinWang.ExistenceSystemLimit

/-!
# Approximate systems with identical entropy production
-/

namespace JabinWang
noncomputable section

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T K C ε : ℝ} {U : Ultrafilter ℕ} {v : Population N d T}
  {q : ℕ → Population N d T} {b g : SpaceTime N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {σ : ℝ}
  {P : Initial N d} {φ : SpaceTime N d → ℝ} {w : Fin N → SpaceTime N d → E}

variable {e : OrthonormalBasis (Fin d) ℝ E}

/-- The distributional interaction is kept fixed. Only the external
field varies, with no change of its divergence. -/
structure FormSystems (e : OrthonormalBasis (Fin d) ℝ E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (σ : ℝ) where
  positive : 0 < σ
  divergence : BoundedDivergence F f e
  G : ℕ → Cell d → E
  approx : FieldApproximation F f e G
  W : Fin d → Fin d → Cell d → ℝ
  Y : Fin d → Cell d → ℝ
  split : KernelSplit κ W Y (4 * kernelNorm κ)

namespace FormSystems

variable (A : FormSystems e F f κ σ)

def system (n : ℕ) : System d E :=
  ⟨σ,A.positive,e,e.orthonormal,A.G n,f,A.approx.multiplier n,A.approx.divergence n,
    κ,A.W,A.Y,_,A.split⟩

theorem production (N : ℕ) (T : ℝ) (n : ℕ) :
    (A.system n).production N T = (A.system 0).production N T := rfl

theorem control (hN : 0 < N) (hT : 0 < T) (hk : NegSobolev κ)
    (hd : NegSobolev (kernelDiv κ)) {n : ℕ} (h : (A.system n).Evolution P T v) :
    FormControl v ((T + fisherBudget N P.S κ f σ T / 4) * N) :=
  form_control hN hT A.positive e hk hd (A.approx.divergence n) h.solution

theorem residual (P : Initial N d) (hv : v.FiniteCost)
    (hg : Gradient v) (n : ℕ) (u : Test N d T) :
    (A.system n).residual P u v =
      (∫ x, P.p x * u.val (0,x) ∂base N d) +
        ((∫ z, regularParticleTest e (A.G n) σ u.val z ∂law v T) +
          particleInteraction (law v T) κ e u.val) := by
  rw [System.residual,(A.system n).generator_integral hv hg u.moving]
  rfl

theorem residual_split (P : Initial N d) (hv : v.FiniteCost)
    (hg : Gradient v) (n : ℕ) (u : Test N d T) :
    (A.system n).residual P u v = (A.system 0).residual P u v +
      ∫ z, driftChange (A.G n) (A.G 0) e u.val z ∂law v T := by
  rw [A.residual P hv hg n u,A.residual P hv hg 0 u]
  have hz : Integrable (regularParticleTest e (A.G 0) σ u.val) (law v T) :=
    ((A.system 0).regular_law hv hg u.moving).1
  have h := funext (regular_change (A.G n) (A.G 0) e σ u.val)
  rw [h,integral_add hz (driftChange_approx A.approx u.moving v n).1]
  ring

end FormSystems

end Existence

end

end JabinWang
