import JabinWang.ShearTransverseTheorem1
import JabinWang.ShearMixedCompact

/-!
# Recovering the speed and background from the total divergence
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

variable {V : Fin (m+1) → Cell (m+1) → ℝ} {G : ℕ → Cell (m+1) → E}

/-- A decomposition of the external velocity into a scalar shear
and a background. The distributional hypothesis is imposed only on
their sum. -/
structure Perturbation (g : Cell m → ℝ) (H : Cell (m+1) → E)
    (e : Fin (m+1) → E) (f : Cell (m+1) → ℝ) (A : ℝ) : Prop where
  divergence : BoundedDivergence (field e g + H) f e
  measurable : Measurable g
  periodic : ∀ z : Fin m → ℤ, Function.Periodic g (fun j => (z j : ℝ))
  transverse : TransverseField H e A
  form : FormMultiplier (fun x => ‖H x‖)

theorem Perturbation.speed (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (h : Perturbation g H e f A) : Speed g := by
  obtain ⟨C,hC⟩ := h.form
  have hi := (h.divergence.norm_integrable e).add hC.integrable
  refine ⟨h.measurable,h.periodic,?_⟩
  apply ((transverse_preserving m).integrable_comp h.measurable.aestronglyMeasurable).mp
  refine hi.mono' (h.measurable.comp (transverse_preserving m).measurable).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  change ‖g (Shear.transverse x)‖ ≤ ‖field e g x + H x‖ + ‖H x‖
  rw [← norm_field e.orthonormal g x]
  simpa only [add_sub_cancel_right] using norm_sub_le (field e g x + H x) (H x)

theorem Perturbation.background (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (h : Perturbation g H e f A) : BoundedDivergence H f e := by
  have hd := h.divergence.sub ((h.speed e).divergence e.orthonormal)
  rwa [sub_zero,add_sub_cancel_left] at hd

theorem Perturbation.of_speed (he : Orthonormal ℝ e) (hg : Speed g)
    (hH : BoundedDivergence H f e) (ht : TransverseField H e A)
    (hb : FormMultiplier (fun x => ‖H x‖)) : Perturbation g H e f A :=
  ⟨mixed_divergence he hg hH,hg.measurable,hg.periodic,ht,hb⟩

theorem Perturbation.of_top (he : Orthonormal ℝ e)
    (hF : BoundedDivergence (field e g + H) f e)
    (hg : Measurable g) (hp : ∀ z : Fin m → ℤ, Function.Periodic g (fun j => (z j : ℝ)))
    (hb : MemLp H ⊤ (torusVolume (m+1))) : ∃ A, Perturbation g H e f A := by
  obtain ⟨A,ha,_⟩ := TransverseField.of_top he hb
  exact ⟨A,hF,hg,hp,ha,(TorusMultiplier.of_top hb.norm).formMultiplier⟩

theorem Perturbation.pure (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hF : BoundedDivergence (field e g) f e) : Perturbation g 0 e f 0 := by
  have hg := speed_of_divergence e hF
  exact ⟨by rwa [add_zero],hg.measurable,hg.periodic,transverse_zero _,
    (TorusMultiplier.of_top (MemLp.zero : MemLp (0 : Cell (m+1) → E) ⊤ (torusVolume (m+1))).norm).formMultiplier⟩

end Shear

end

end JabinWang
