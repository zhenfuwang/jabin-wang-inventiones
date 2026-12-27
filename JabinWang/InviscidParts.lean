import JabinWang.InviscidLaplacian
import JabinWang.InviscidSlab
import JabinWang.InviscidTransfer

/-!
# Spacetime integration by parts for a bounded vector field

An integrable distributional divergence is tested on one coordinate
of the particle law at a time. The resulting pairing only involves
the weak particle gradient and the bounded vector field.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {s t C : ℝ}
  {v : ℝ → Fin d → Cell d → ℝ} {k : ℝ × Cell d → ℝ}

structure DivergencePath (v : ℝ → Fin d → Cell d → ℝ) (k : ℝ × Cell d → ℝ)
    (C t : ℝ) : Prop where
  vector : ∀ j, Measurable (fun z : ℝ × Cell d => v z.1 j z.2)
  bound : ∀ q ∈ Icc 0 t, ∀ j x, |v q j x| ≤ C
  slices : ∀ᵐ q ∂volume.restrict (Icc 0 t), CellDivergence (v q) (fun x => k (q, x))

noncomputable def gradientAction (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (v : ℝ → Fin d → Cell d → ℝ) (s : ℝ) :=
  ∑ i, ∑ j, ∫ z, ⟪w i z, e j⟫ * v z.1 j (z.2 i) ∂configurationMeasure (torusVolume d) N s

theorem DivergencePath.coordinate (h : DivergencePath v k C t) (hs : s ∈ Icc 0 t)
    (hg : GradientSlab ρ w e s) (i : Fin N)
    (hk : Integrable (k ∘ timePosition i) (particleLaw (jointVolume N d) ρ s)) :
    (∫ z, k (timePosition i z) ∂particleLaw (jointVolume N d) ρ s) =
      -(∑ j, ∫ z, ⟪w i z, e j⟫ * v z.1 j (z.2 i) ∂configurationMeasure (torusVolume d) N s) := by
  let m := configurationMeasure (torusVolume d) N s
  let W := fun (j : Fin d) (z : ℝ × (Fin N → Cell d)) => ⟪w i z, e j⟫
  let V := fun (j : Fin d) (z : ℝ × (Fin N → Cell d)) => v z.1 j (z.2 i)
  have hw (j) : Integrable (W j) m := (hg.data i).gradient.inner_const (e j)
  have ht : ∀ᵐ z ∂m, z.1 ∈ Icc 0 t :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      fun _ hq => Icc_subset_Icc_right hs.2 (Ioc_subset_Icc_self hq))
  have hv (j) : MemLp (V j) ∞ m := by
    have hπ : Measurable (timePosition (X := Cell d) i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact memLp_top_of_bound ((h.vector j).comp hπ).aestronglyMeasurable C
      (ht.mono fun z hz => h.bound z.1 hz j _)
  have hi (j) (_ : j ∈ Finset.univ) : Integrable (fun z => W j z * V j z) m :=
    (hw j).mul_of_top_left (hv j)
  have hprod := (hg.probability.spacetime_integrable le_rfl).mp hk
  have he := (hg.probability.spacetime_integral (right_mem_Icc.mpr hs.1) hk).1
  dsimp only [Function.comp_apply] at he
  rw [he, intervalIntegral.integral_of_le hs.1, ← integral_finset_sum Finset.univ hi,
    integral_prod _ (integrable_finset_sum _ hi), ← integral_neg]
  apply integral_congr_ae
  have hsub : Set.Ioc 0 s ⊆ Icc 0 t := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
  filter_upwards [hprod.prod_right_ae, ae_all_iff.mpr (fun j => (hw j).prod_right_ae),
    ae_all_iff.mpr (fun j => (hi j (mem_univ j)).prod_right_ae),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hg.slices,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hg.probability.probability,
    ae_restrict_of_ae_restrict_of_subset hsub h.slices] with q hq hwq hiq hj hp hh
  have hu := hh.marginal i hj (integrable_of_integral_eq_one hp.2) hwq hq
  rw [integral_finset_sum Finset.univ (fun j _ => hiq j)]
  exact hu

theorem DivergencePath.integral (h : DivergencePath v k C t) (hs : s ∈ Icc 0 t)
    (hg : GradientSlab ρ w e s)
    (hk : ∀ i, Integrable (k ∘ timePosition i) (particleLaw (jointVolume N d) ρ s)) :
    (∫ z, movingSum N k z ∂particleLaw (jointVolume N d) ρ s) = -gradientAction w e v s := by
  unfold movingSum gradientAction
  erw [integral_finset_sum Finset.univ (fun i _ => hk i), ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => h.coordinate hs hg i (hk i)

end JabinWang.Inviscid
