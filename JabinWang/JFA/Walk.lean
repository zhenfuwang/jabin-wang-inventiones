import JabinWang.JFA.CubeAction

/-!
# Alternating velocity and free-streaming steps

We keep both intermediate densities. The drift is sampled before the
velocity step, and the current is paired against the density just after
it. In particular, the current never differentiates a representative
across a boundary in position.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
variable {J Y : Type*} [MeasurableSpace Y] {m : Measure Y} {p : Y → ℝ}

def Shuffle.push (D : Shuffle m) (p : Y → ℝ) := p ∘ D.back

theorem Shuffle.density (D : Shuffle m) (hp : Density m p) : Density m (D.push p) :=
  ⟨hp.measurable.comp D.rev,fun _ => hp.nonneg _,(D.pull hp.measurable).trans hp.mass⟩

theorem Shuffle.entropy (D : Shuffle m) (hp : Density m p) :
    H m (D.push p) = H m p := D.pull (boltz_measurable hp.measurable)

theorem Shuffle.finite (D : Shuffle m) (hi : Integrable (boltz p) m) :
    Integrable (boltz (D.push p)) m := D.inverse.integrable_comp_of_integrable hi

/-- The velocity rule can depend on the current one-particle law. -/
structure Rule (m : Measure Y) (J : Type*) where
  stream : Shuffle m
  kick : ∀ p, Density m p → (J → Bool) → Shuffle m

variable [Fintype J] [DecidableEq J] (R : Rule m J) (hp : Density m p)

namespace Rule

def iterate : ℕ → {q // Density m q}
  | 0 => ⟨p,hp⟩
  | n+1 =>
    let q := iterate n
    ⟨_, R.stream.density (density (R.kick q.1 q.2) q.2)⟩

def pre (n : ℕ) : Y → ℝ := (R.iterate hp n).1

theorem pre_density (n : ℕ) : Density m (R.pre hp n) := (R.iterate hp n).2

def shifts (n : ℕ) := R.kick (R.pre hp n) (R.pre_density hp n)

def post (n : ℕ) := advance (R.shifts hp n) (R.pre hp n)

def flux (r : ℝ) (n : ℕ) := current (R.shifts hp n) r (R.pre hp n)

theorem post_density (n : ℕ) : Density m (R.post hp n) :=
  density _ (R.pre_density hp n)

@[simp] theorem pre_zero : R.pre hp 0 = p := rfl

theorem pre_succ (n : ℕ) : R.pre hp (n+1) = R.stream.push (R.post hp n) := rfl

theorem pre_finite (hi : Integrable (boltz p) m) (n : ℕ) :
    Integrable (boltz (R.pre hp n)) m := by
  induction n with
  | zero => exact hi
  | succ n ih => exact R.stream.finite (advance_entropy (R.shifts hp n) (R.pre_density hp n) ih)

theorem post_finite (hi : Integrable (boltz p) m) (n : ℕ) :
    Integrable (boltz (R.post hp n)) m :=
  advance_entropy _ (R.pre_density hp n) (R.pre_finite hp hi n)

def loss (r : ℝ) (n : ℕ) := ∫ y, cost (R.post hp n) (R.flux hp r n) y ∂m

theorem loss_nonneg (r : ℝ) (n : ℕ) : 0 ≤ R.loss hp r n :=
  integral_nonneg (cost_nonneg (R.post_density hp n).nonneg _)

theorem entropy_step (hi : Integrable (boltz p) m) (r : ℝ) (n : ℕ) :
    H m (R.pre hp (n+1)) + r^2 / 2 * R.loss hp r n ≤ H m (R.pre hp n) := by
  rw [pre_succ,R.stream.entropy (R.post_density hp n)]
  exact step_entropy _ (R.pre_density hp n) (R.pre_finite hp hi n) _

theorem entropy_sum (hi : Integrable (boltz p) m) (r : ℝ) (n : ℕ) :
    H m (R.pre hp n) + r^2 / 2 * ∑ k ∈ Finset.range n, R.loss hp r k ≤ H m p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, R.entropy_step hp hi r n]

theorem entropy_pre (hi : Integrable (boltz p) m) (n : ℕ) :
    H m (R.pre hp n) ≤ H m p := by
  simpa using R.entropy_sum hp hi 0 n

theorem entropy_post (hi : Integrable (boltz p) m) (n : ℕ) :
    H m (R.post hp n) ≤ H m p := by
  rw [← R.stream.entropy (R.post_density hp n), ← pre_succ]
  exact R.entropy_pre hp hi _

theorem integrable_flux (r : ℝ) (n : ℕ) (j : J) : Integrable (R.flux hp r n j) m :=
  integrable_current _ (R.pre_density hp n) r j

theorem measurable_flux (r : ℝ) (n : ℕ) (j : J) : Measurable (R.flux hp r n j) :=
  measurable_current _ (R.pre_density hp n) r j

theorem integrable_action (r : ℝ) (n : ℕ) (j : J) :
    Integrable (fun y => action (R.post hp n y) (R.flux hp r n j y)) m :=
  action_integrable _ (R.pre_density hp n) r j

theorem integrable_cost (r : ℝ) (n : ℕ) :
    Integrable (cost (R.post hp n) (R.flux hp r n)) m :=
  cost_integrable _ (R.pre_density hp n) r

end Rule

end
end JabinWang.JFA.Split
