import JabinWang.JFA.CutoffIntegral

/-!
# Single-site testing and velocity integration by parts with one cutoff
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff
noncomputable section

variable {ι V Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}

/-- Velocity divergence of a vector field on time and phase space. -/
def divV (e : OrthonormalBasis (Fin d) ℝ V) (G : Point V → V) (u : Point V) :=
  ∑ j, fderiv ℝ (fun z => ⟪e j,G z⟫) u (0,0,e j)

/-- Derivative along free streaming. -/
def streaming (φ : Point V → ℝ) (u : Point V) := fderiv ℝ φ u (1,u.2.2,0)

/-- Kinetic transport applied to a one-particle test in the moving system. -/
def material (X : Coordinates ι Y V) (b U : ℝ → Y → ι → V) (τ : ℝ) (i : ι)
    (φ : Point V → ℝ) (w : ℝ × Y) := fderiv ℝ φ (X.view i w)
      (1,(X.site w.2 i).2,b w.1 w.2 i - τ • U w.1 w.2 i)

def byParts (X : Coordinates ι Y V) (U : ℝ → Y → ι → V) (i : ι)
    (e : OrthonormalBasis (Fin d) ℝ V) (G : Point V → V) (w : ℝ × Y) :=
  divV e G (X.view i w) + ⟪U w.1 w.2 i,G (X.view i w)⟫

variable [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {m : Measure Y} [SigmaFinite m] {X : Coordinates ι Y V}
  {p : ℝ → Y → ℝ} {b U : ℝ → Y → ι → V} {T τ σ t : ℝ}
  {φ : Point V → ℝ} {G : Point V → V} {B : Boundary Y}

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem WeakRule.site_cutoff {A : ℝ × Y → ℝ × Y} {c : ℝ × Y → ℝ} {r : ℝ}
    (h : WeakRule m p T A c r B) (D : Boundary Y) (hD : ∀ n, B.Glued (D.cutoff n)) (hp : DensityPath m p T) (ht : t ∈ Icc 0 T)
    (hm : Measurable A) (i : ι) (hφ : ContDiff ℝ ∞ φ)
    {C : ℝ} (hb : ∀ s ∈ Icc 0 T, ∀ z, ‖φ (s,z)‖ ≤ C)
    {g : ℝ × Y → ℝ} (he : ∀ w : ℝ × Y, fderiv ℝ φ (X.view i w) (X.view i (A w)) +
        c w * φ (X.view i w) = g w) :
    B.Glued (φ ∘ X.view i) → CutoffIntegral D.fold (flow m p t) g
      (r * (pairing m p (φ ∘ X.view i) t - pairing m p (φ ∘ X.view i) 0)) := by
  have hu : weakOp A c (φ ∘ X.view i) = g := by
    funext w
    rw [weakOp, ((hφ.differentiable (by simp) _).hasFDerivAt.comp w
      (X.view i).hasFDerivAt).fderiv]
    exact he w
  rw [← hu]
  intro hF
  exact h.exhaust D hD hF hp ht (hφ.comp (X.view i).contDiff) (fun s hs y => hb s hs (X.site y i)) hm

namespace KineticLaw

variable (h : KineticLaw X m p b U τ T B)
include h

omit [SigmaFinite m] [FiniteDimensional ℝ Y] in
theorem velocity_measurable [Fintype ι] : Measurable (X.velocity b U τ) := by
  have hu : Measurable (fun w : ℝ × Y => fun i => b w.1 w.2 i - τ • U w.1 w.2 i) :=
    measurable_pi_lambda _ fun i => (h.drift i).sub (measurable_const.smul (h.measurable i))
  exact measurable_const.prodMk (X.continuous_move.measurable.comp (measurable_snd.prodMk hu))

theorem material_cutoff [Fintype ι] (ht : t ∈ Icc 0 T) (i : ι)
    (hφ : ContDiff ℝ ∞ φ) {C : ℝ} (hb : ∀ s ∈ Icc 0 T, ∀ z, ‖φ (s,z)‖ ≤ C) :
    B.Glued (φ ∘ X.view i) → CutoffIntegral B.fold (flow m p t) (material X b U τ i φ)
      (pairing m p (φ ∘ X.view i) t - pairing m p (φ ∘ X.view i) 0) := by
  rw [← one_mul (_ - _)]
  exact h.transport.site_cutoff B B.cutoff_glued h.path ht h.velocity_measurable i hφ hb fun w =>
    by rw [X.view_velocity, zero_mul, add_zero]; rfl

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem parts_cutoff (ht : t ∈ Icc 0 T) (hτ : 0 < τ)
    (i : ι) (e : OrthonormalBasis (Fin d) ℝ V)
    (hG : ContDiff ℝ ∞ G) {D : ℝ} (hg : ∀ s ∈ Icc 0 T, ∀ z, ‖G (s,z)‖ ≤ D) :
    CutoffIntegral B.fold (flow m p t) (byParts X U i e G) 0 := by
  let g j (w : ℝ × Y) := fderiv ℝ (fun z => ⟪e j,G z⟫) (X.view i w) (0,0,e j) +
    ⟪U w.1 w.2 i,e j⟫ * ⟪e j,G (X.view i w)⟫
  have hu (j) : CutoffIntegral B.fold (flow m p t) (g j) 0 := by
    have hb : ∀ s ∈ Icc 0 T, ∀ z, ‖⟪e j,G (s,z)⟫‖ ≤ D := by
      intro s hs z
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [e.norm_eq_one,one_mul]; exact hg s hs z)
    have hr := (h.score hτ i (e j)).site_cutoff (X := X) (g := g j)
      B (fun _ => Boundary.free_glued _) h.path ht measurable_const i (contDiff_const.inner ℝ hG) hb
      (fun w => by rw [X.view_kick]) (Boundary.free_glued _)
    rwa [zero_mul] at hr
  have hsum := CutoffIntegral.sum (v := fun _ => 0) hu
  have he : (fun w => ∑ j, g j w) = byParts X U i e G := by
    funext w
    simp only [g, Finset.sum_add_distrib, e.sum_inner_mul_inner, byParts, divV]
  rwa [he, Finset.sum_const_zero] at hsum

/-- A bounded scalar test and a bounded vector test can be paired before
integrating. Only their combination must be integrable. The vector test
is not needed for a nondiffusive reference. -/
theorem pairedOn [Fintype ι] (ht : t ∈ Icc 0 T) (hσ : σ = 0 ∨ 0 < τ)
    (i : ι) (e : OrthonormalBasis (Fin d) ℝ V)
    (hφ : ContDiff ℝ ∞ φ) {C : ℝ} (hb : ∀ s ∈ Icc 0 T, ∀ z, ‖φ (s,z)‖ ≤ C)
    (hG : ContDiff ℝ ∞ G) {D : ℝ} (hg : ∀ s ∈ Icc 0 T, ∀ z, ‖G (s,z)‖ ≤ D)
    (hF : B.Glued (φ ∘ X.view i))
    {g : ℝ × Y → ℝ} (hi : Integrable g (flow m p t))
    (he : ∀ w : ℝ × Y, material X b U τ i φ w - σ * byParts X U i e G w = g w) :
    pairing m p (φ ∘ X.view i) t - pairing m p (φ ∘ X.view i) 0 =
      ∫ w, g w ∂flow m p t := by
  have ha : CutoffIntegral B.fold (flow m p t) (fun w => σ * byParts X U i e G w) 0 := by
    rcases hσ with rfl | hτ
    · simp only [zero_mul]; exact CutoffIntegral.zero _ _
    · simpa only [mul_zero] using (h.parts_cutoff ht hτ i e hG hg).scale σ
  have hl := (h.material_cutoff ht i hφ hb hF).sub ha
  rw [sub_zero,show (fun w => material X b U τ i φ w - σ * byParts X U i e G w) = g
    from funext he] at hl
  exact hl.eq hi

omit h in
theorem paired [Fintype ι] (h : KineticLaw X m p b U τ T) (ht : t ∈ Icc 0 T) (hσ : σ = 0 ∨ 0 < τ)
    (i : ι) (e : OrthonormalBasis (Fin d) ℝ V)
    (hφ : ContDiff ℝ ∞ φ) {C : ℝ} (hb : ∀ s ∈ Icc 0 T, ∀ z, ‖φ (s,z)‖ ≤ C)
    (hG : ContDiff ℝ ∞ G) {D : ℝ} (hg : ∀ s ∈ Icc 0 T, ∀ z, ‖G (s,z)‖ ≤ D)
    {g : ℝ × Y → ℝ} (hi : Integrable g (flow m p t))
    (he : ∀ w : ℝ × Y, material X b U τ i φ w - σ * byParts X U i e G w = g w) :
    pairing m p (φ ∘ X.view i) t - pairing m p (φ ∘ X.view i) 0 =
      ∫ w, g w ∂flow m p t :=
  h.pairedOn ht hσ i e hφ hb hG hg (Boundary.free_glued _) hi he

end KineticLaw
end
end JabinWang.JFA
