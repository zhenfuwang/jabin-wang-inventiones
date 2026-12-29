import JabinWang.JFA.KineticShear

/-!
# Velocity directions for a single law and for the joint law
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped RealInnerProductSpace
variable {ι Y V : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Coordinates ι Y V} {d N : ℕ}

/-- Velocity perturbation in configuration space. -/
def vector (X : Coordinates ι Y V) (b : ι → V) := ∑ i, X.kick i (b i)

theorem vector_move (hX : CanonicalFrame X) (y : Y) (b : ι → V) :
    X.move y b = X.move y 0 + vector X b := by
  simpa [vector] using hX.affine y 0 b (-1)

theorem vector_zero (hX : CanonicalFrame X) (b : ι → V) : vector X b = X.move 0 b := by
  have hz := hX.growth 0 0
  have he : X.move 0 0 = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hz) (norm_nonneg _))
  rw [vector_move hX,he,zero_add]

theorem vector_bound (hX : CanonicalFrame X) {b : ι → V} {M : ℝ} (hb : ∀ i, ‖b i‖ ≤ M) :
    ‖vector X b‖ ≤ Fintype.card ι * M := by
  rw [vector_zero hX]
  refine (hX.growth 0 b).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i

theorem vector_single (b : Unit → V) : vector (single V) b = (0,b ()) := by
  rw [vector_zero (frame_single V)]
  rfl

theorem vector_particles (b : Fin N → V) (i : Fin N) :
    vector (particles N V) b i = (0,b i) := by
  rw [vector_zero (frame_particles N V)]
  rfl

variable (e : OrthonormalBasis (Fin d) ℝ V)

def noise (e : OrthonormalBasis (Fin d) ℝ V) (ω : ι × Fin d → Bool) (i : ι) : V :=
  ∑ j, coin ω (i,j) • e j

def increment (e : OrthonormalBasis (Fin d) ℝ V) (h r : ℝ) (b : ι → V)
    (ω : ι × Fin d → Bool) (i : ι) := h • b i + r • noise e ω i

def axis (X : Coordinates ι Y V) (e : OrthonormalBasis (Fin d) ℝ V)
    (j : ι × Fin d) := X.kick j.1 (e j.2)

omit [Fintype ι] in
theorem noise_bound (ω : ι × Fin d → Bool) (i : ι) : ‖noise e ω i‖ ≤ d := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_smul,Real.norm_eq_abs,e.norm_eq_one]

omit [Fintype ι] in
theorem increment_bound (h r : ℝ) (b : ι → V) (ω : ι × Fin d → Bool) (i : ι) :
    ‖increment e h r b ω i‖ ≤ |h| * ‖b i‖ + |r| * d := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (noise_bound e ω i) (abs_nonneg _))

theorem vector_noise (hX : CanonicalFrame X) (ω : ι × Fin d → Bool) :
    vector X (noise e ω) = ∑ j, coin ω j • axis X e j := by
  rw [vector,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  let A : V →ₗ[ℝ] Y := (hX.linear i).mk' (X.kick i)
  change A (∑ j, coin ω (i,j) • e j) = ∑ j, coin ω (i,j) • A (e j)
  rw [map_sum]
  simp only [map_smul]

theorem vector_increment (hX : CanonicalFrame X) (h r : ℝ) (b : ι → V)
    (ω : ι × Fin d → Bool) :
    vector X (increment e h r b ω) = h • vector X b + r • vector X (noise e ω) := by
  unfold vector
  rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let A : V →ₗ[ℝ] Y := (hX.linear i).mk' (X.kick i)
  change A (h • b i + r • noise e ω i) = h • A (b i) + r • A (noise e ω i)
  rw [map_add,map_smul,map_smul]

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem noise_component (i : ι) (j : Fin d) (ω : ι × Fin d → Bool) :
    ⟪e j,noise e ω i⟫ = coin ω (i,j) := by
  simp [noise,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal]

theorem noise_mean (i : ι) (v : V) : (𝔼 ω, ⟪v,noise e ω i⟫) = 0 := by
  simp only [noise,inner_sum,Finset.expect_sum_comm,real_inner_smul_right,
    ← Finset.expect_mul,mean_coin,zero_mul,Finset.sum_const_zero]

end
end JabinWang.JFA.Split
