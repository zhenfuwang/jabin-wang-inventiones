import JabinWang.ShearOccupation
import JabinWang.PeriodicCoordinatePerturbation

/-!
# A common heat evolution for all admissible shears
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

open PeriodicFlow

variable {e₀ : OrthonormalBasis (Fin (m+1)) ℝ E} {θ : ℝ}

def Lifted (p : State N m → ℝ) : Prop := UniformComplement (Fin.succEmb m) p

abbrev HeatFlow (p : State N m → ℝ) (ρ : ℝ → State N m → ℝ) (w : Fin N → Slab N m → E)
    (e₀ : OrthonormalBasis (Fin (m+1)) ℝ E) (θ σ T : ℝ) :=
  CoordinateSolution (Fin.succEmb m) p ρ w e₀ 0 0 θ σ T

theorem coefficients (m : ℕ) : CoordinateCoefficients (Fin.succEmb m) 0 0 :=
  ⟨fun _ => ⟨contDiff_const,fun _ _ => rfl⟩,fun _ => ⟨contDiff_const,fun _ _ => rfl⟩,
    fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ => by simp⟩

theorem heat_flow (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e₀ : OrthonormalBasis (Fin (m+1)) ℝ E) (hp : FiniteEntropyDensity (base N m) p)
    (hl : Lifted p) : ∃ ρ w, HeatFlow p ρ w e₀ θ σ T :=
  coordinate_solution hN hT hθ hle e₀ (coefficients m)
    ((absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite) hl

theorem transverse_drift (he : Orthonormal ℝ e) (hF : BoundedDivergence (field e g) 0 e)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (ha : Parallel κ) :
    TransverseDrift (Fin.succEmb m) e (field e g) κ := by
  refine ⟨hF,fun j => ae_of_all _ fun x => ?_,hk,hd,fun j => ha j.succ (Fin.succ_ne_zero j)⟩
  change ⟪g (transverse x) • e 0,e j.succ⟫ = 0
  simp [real_inner_smul_left,orthonormal_iff_ite.mp he,(Fin.succ_ne_zero j).symm]

theorem smooth_zero (e : Fin (m+1) → E) : smoothField e 0 = 0 := by
  funext x
  simp [smoothField]

theorem div_zero (m : ℕ) :
    classicalDivergence (0 : Fin (m+1) → Cell (m+1) → ℝ) = 0 := by
  funext x
  simp [classicalDivergence,cellPartial]

theorem kernel_zero (m : ℕ) :
    functionKernel (0 : Fin (m+1) → Cell (m+1) → ℝ) = 0 := by
  funext j φ
  simp [functionKernel]

theorem free_solution (h : HeatFlow p ρ w e₀ θ σ T) :
    Proposition1Solution p ρ w e₀ (field e₀ 0) 0 0 θ σ T := by
  have he : field e₀ 0 = 0 := funext fun x => by simp [field]
  simpa only [smooth_zero,div_zero,kernel_zero,he] using h.solution

theorem heat_occupation (h : HeatFlow p ρ w e₀ θ σ T) (ha : 2 < a) (hd : a < m)
    (hi : InitialMoment p (a - 2)) : Occupation ρ T a :=
  occupation e₀.orthonormal (parallel_zero m) (free_solution h) h.time.le h.positive ha hd hi

end

end Shear

end JabinWang
