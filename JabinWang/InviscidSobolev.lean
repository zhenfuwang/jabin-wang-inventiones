import JabinWang.InviscidFluxTime
import JabinWang.InviscidConvergence
import JabinWang.SobolevTime

/-!
# The first order Sobolev hypotheses for the reference solution

The spatial derivative witnesses are chosen separately on almost
every time slice. All bounds are essential bounds on a single cell.
The initial data enter only through the pairing in equation (2).
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal ContDiff

variable {d : ℕ} {r : ℝ → Cell d → ℝ} {t c B C : ℝ} {p ψ : Cell d → ℝ}

structure W1Slice (p : Cell d → ℝ) (B C : ℝ) : Prop where
  bounded : ∀ᵐ x ∂torusVolume d, |p x| ≤ B
  gradient : ∃ G, TorusW11 p G ∧ ∀ j, ∀ᵐ x ∂torusVolume d, |G j x| ≤ C

structure W1Reference (r : ℝ → Cell d → ℝ) (t c B C : ℝ) : Prop where
  measurable : Measurable (Function.uncurry r)
  periodic : ∀ b : Fin d → ℤ, Function.Periodic (r 0) (fun j => (b j : ℝ))
  initial : (∫ x, r 0 x ∂torusVolume d) = 1
  lower : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d, c ≤ r s x
  spatial : ∀ᵐ s ∂volume.restrict (Icc 0 t), W1Slice (r s) B C
  density_nonneg : 0 ≤ B
  gradient_nonneg : 0 ≤ C

theorem W1Slice.periodic (h : W1Slice p B C) :
    ∀ b : Fin d → ℤ, Function.Periodic p (fun j => (b j : ℝ)) :=
  h.gradient.choose_spec.1.periodic

theorem W1Slice.integrable (h : W1Slice p B C) : Integrable p (torusVolume d) :=
  h.gradient.choose_spec.1.integrable

theorem W1Slice.cover (h : W1Slice p B C) : ∀ᵐ x ∂volume, |p x| ≤ B :=
  periodic_ae_bound h.periodic h.bounded

theorem W1Slice.lipschitz (h : W1Slice p B C) (hC : 0 ≤ C) :
    ∃ u : Cell d → ℝ, u =ᵐ[volume] p ∧
      ∀ x y, dist (u x) (u y) ≤ d * C * dist x y := by
  obtain ⟨G, hg, hb⟩ := h.gradient
  exact exists_lipschitz_of_weak_bound (g := G) hC hg.locally_integrable
    (fun j => (hg.weak j).weak_L1 hg.periodic hg.integrable (hg.periodic_grad j)
      (hg.integrable_grad j)) (fun j => periodic_ae_bound (hg.periodic_grad j) (hb j))

namespace W1Reference

theorem slab_bound (h : W1Reference r t c B C) :
    ∀ᵐ z ∂cellSlab d t, ‖r z.1 z.2‖ ≤ B :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_le h.measurable.norm measurable_const)).mpr
    (h.spatial.mono fun _ hs => hs.bounded)

theorem cell_top (h : W1Reference r t c B C) :
    MemLp (Function.uncurry r) ∞ (cellSlab d t) :=
  memLp_top_of_bound h.measurable.aestronglyMeasurable B h.slab_bound

theorem pairing (h : W1Reference r t c B C) (ht : 0 ≤ t) (hψ : PeriodicTest ψ) :
    IntervalIntegrable (cellObservation r ψ) volume 0 t := by
  obtain ⟨A, ha⟩ := hψ.bounded
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  have hi := (h.cell_top.integrable le_top).mul_of_top_left (memLp_top_of_bound
    (hψ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable A
    (ae_of_all _ fun z => ha z.2))
  exact hi.integral_prod_left

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {K : Fin d → Cell d → ℝ} {σ : ℝ}

theorem mass (h : W1Reference r t c B C) (ht : 0 ≤ t)
    (heq : FunctionFluxEquation K F r e σ t) :
    ∀ᵐ q ∂volume.restrict (Icc 0 t), (∫ x, r q x ∂torusVolume d) = 1 := by
  have hψ : PeriodicTest (fun _ : Cell d => (1 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  have hc (j : Fin d) (a : ℝ) : cellPartial j (fun _ : Cell d => a) = fun _ => 0 := by
    funext x
    simp [cellPartial]
  have hf : fluxObservation K F r e σ (fun _ => 1) = fun _ => 0 := by
    funext s
    simp [fluxObservation, cellFluxAction, hc]
  have hi := h.pairing ht hψ
  have hu := function_flux_balance heq hψ hi
  rw [hf] at hu
  have ha := (interior_time_balance hu ht hi intervalIntegrable_const).endpoints ht
  simpa [cellObservation, h.initial, sub_eq_zero] using ha

end W1Reference
end JabinWang.Inviscid
