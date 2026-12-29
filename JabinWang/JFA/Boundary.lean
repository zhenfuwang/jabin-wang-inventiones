import JabinWang.JFA.KineticBump

/-!
# Smooth tests on identified faces

A test on the cover descends to the quotient if its germs agree at
identified points. The identification is by translation. Only a
bounded set of the projected coordinates is involved. Taking the
empty relation recovers testing on a vector space.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Boundary (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  rel : Y → Y → Prop
  pos : Y →L[ℝ] Y
  radius : ℝ
  positive : 0 < radius
  faces : ∀ x y, rel x y → ‖pos x‖ < radius ∧ ‖pos y‖ < radius ∧ pos (y-x) = y-x

namespace Boundary

def free (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Boundary Y :=
  ⟨fun _ _ => False,0,1,one_pos,fun _ _ h => h.elim⟩

variable (B : Boundary Y) {F G : Type*}

/-- Matching the germs also matches all spatial and time derivatives. -/
def Glued (ψ : ℝ × Y → F) :=
  ∀ x y, B.rel x y → ∀ t : ℝ,
    ∀ᶠ w in 𝓝 (t,x), ψ (w + (0,y-x)) = ψ w

theorem free_glued (ψ : ℝ × Y → F) : (free Y).Glued ψ :=
  fun _ _ h => False.elim h

variable {B} {ψ : ℝ × Y → F} {φ : ℝ × Y → F}

theorem Glued.comp (h : B.Glued ψ) (f : F → G) : B.Glued (f ∘ ψ) :=
  fun x y hxy t => (h x y hxy t).mono fun _ hw => congrArg f hw

theorem Glued.mul [Mul F] (h : B.Glued ψ) (g : B.Glued φ) : B.Glued (ψ * φ) :=
  fun x y hxy t => ((h x y hxy t).and (g x y hxy t)).mono fun _ hw =>
    congrArg₂ (· * ·) hw.1 hw.2

theorem Glued.sum [AddCommMonoid F] {ι : Type*} [Fintype ι] {f : ι → ℝ × Y → F}
    (h : ∀ i, B.Glued (f i)) : B.Glued (fun w => ∑ i, f i w) := by
  intro x y hxy t
  filter_upwards [eventually_all.mpr fun i => h i x y hxy t] with w hw
  exact Finset.sum_congr rfl fun i _ => hw i

variable (B) [FiniteDimensional ℝ Y]

/-- A compactly supported smooth map that is the identity on the
projected coordinates near all faces. -/
def trim (y : Y) := bump Y B.positive y • y

theorem trim_smooth : ContDiff ℝ ∞ B.trim :=
  (bump Y B.positive).contDiff.smul contDiff_id

theorem trim_compact : HasCompactSupport B.trim :=
  (bump Y B.positive).hasCompactSupport.smul_right

theorem trim_near {x : Y} (h : ‖B.pos x‖ < B.radius) :
    ∀ᶠ y in 𝓝 x, B.trim (B.pos y) = B.pos y := by
  have hm : B.pos x ∈ Metric.ball (0 : Y) (bump Y B.positive).rIn := by
    rw [Metric.mem_ball,dist_zero_right]
    exact h
  filter_upwards [B.pos.continuous.continuousAt.eventually
    ((bump Y B.positive).eventuallyEq_one_of_mem_ball hm)] with y hy
  exact (congrArg (fun a : ℝ => a • B.pos y) hy).trans (one_smul ℝ _)

/-- This map collapses position near the cell and coincides with
the identity for sufficiently large projected coordinates. -/
def fold (w : ℝ × Y) := w - (0,B.trim (B.pos w.2))

theorem fold_smooth : ContDiff ℝ ∞ B.fold :=
  contDiff_id.sub (contDiff_const.prodMk (B.trim_smooth.comp (B.pos.contDiff.comp contDiff_snd)))

theorem glued_fold : B.Glued B.fold := by
  intro x y h t
  obtain ⟨hx,hy,hp⟩ := B.faces x y h
  have ht : Tendsto (fun w : ℝ × Y => w.2 + (y-x)) (𝓝 (t,x)) (𝓝 y) := by
    have hh : Continuous (fun w : ℝ × Y => w.2 + (y-x)) := continuous_snd.add continuous_const
    simpa using hh.tendsto (t,x)
  filter_upwards [continuous_snd.continuousAt.eventually (B.trim_near hx),
    ht.eventually (B.trim_near hy)] with w hw hv
  simp only [fold, Prod.snd_add, hw, hv]
  rw [map_add, hp]
  ext <;> simp

end Boundary
end
end JabinWang.JFA
