import JabinWang.PeriodicCalculus
import JabinWang.SobolevEmbedding

/-!
# The transport product rule on the torus

A field with integrable components and integrable weak divergence can
be multiplied by the reference density. Mollifying the density gives
smooth periodic tests. The uniform bounds on the mollified density and
its gradient allow passage to the limit against the original L¹ field.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped Topology

variable {d : ℕ} {v : Fin d → Cell d → ℝ} {f r ψ : Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {M : ℝ}

/-- The two terms in the weak divergence of the flux are integrable. -/
theorem SpatialSobolev.transport_integrable (h : SpatialSobolev r D M)
    (hv : ∀ j, Integrable (v j) (torusVolume d)) (hf : Integrable f (torusVolume d)) :
    Integrable (fun x => (∑ j, v j x * D.grad j x) + r x * f x) (torusVolume d) := by
  have hg (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun x => v j x * D.grad j x) (torusVolume d) := by
    have hb : ∀ᵐ x ∂torusVolume d, ‖D.grad j x‖ ≤ sobolevGradientBound d M :=
      ae_restrict_of_ae (h.gradient j)
    simpa only [mul_comm] using (hv j).bdd_mul' (h.grad j).measurable.aestronglyMeasurable hb
  have hr : ∀ᵐ x ∂torusVolume d, ‖r x‖ ≤ sobolevGradientBound d M :=
    ae_restrict_of_ae (h.density.essential_bound h.grad h.weak.1)
  exact (integrable_finset_sum Finset.univ hg).add
    (hf.bdd_mul' h.density.measurable.aestronglyMeasurable hr)

/-- A smooth periodic test is a bounded multiplier of the cell L¹ space. -/
private theorem test_mul_integrable (hψ : PeriodicTest ψ) (hf : Integrable f (torusVolume d)) :
    Integrable (fun x => ψ x * f x) (torusVolume d) :=
  hf.bdd_mul hψ.1.continuous.aestronglyMeasurable hψ.bounded

private theorem smooth_transport_pairing
    (hv : ∀ j, Integrable (v j) (torusVolume d))
    (hd : ∀ φ, PeriodicTest φ → (∫ x, f x * φ x ∂torusVolume d) =
      -(∑ j, ∫ x, v j x * cellPartial j φ x ∂torusVolume d))
    (hr : PeriodicTest r) (hψ : PeriodicTest ψ) :
    (∑ j, ∫ x, r x * (cellPartial j ψ x * v j x) ∂torusVolume d) =
      -((∑ j, ∫ x, cellPartial j r x * (ψ x * v j x) ∂torusVolume d) +
        ∫ x, r x * (ψ x * f x) ∂torusVolume d) := by
  have hp : PeriodicTest (r * ψ) := by
    refine ⟨hr.1.mul hψ.1, fun b x => ?_⟩
    simp only [Pi.mul_apply, hr.2 b x, hψ.2 b x]
  have hl : (∫ x, f x * (r * ψ) x ∂torusVolume d) =
      ∫ x, r x * (ψ x * f x) ∂torusVolume d := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply]
    ring
  have he (j : Fin d) : (∫ x, v j x * cellPartial j (r * ψ) x ∂torusVolume d) =
      (∫ x, r x * (cellPartial j ψ x * v j x) ∂torusVolume d) +
      ∫ x, cellPartial j r x * (ψ x * v j x) ∂torusVolume d := by
    rw [← integral_add (test_mul_integrable hr (test_mul_integrable (hψ.partial j) (hv j)))
      (test_mul_integrable (hr.partial j) (test_mul_integrable hψ (hv j)))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [cellPartial, fderiv_mul (hr.1.differentiable (by simp) x)
      (hψ.1.differentiable (by simp) x), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have h := hd _ hp
  simp_rw [hl, he, Finset.sum_add_distrib] at h
  linarith only [h]

/-- The same uniform bound is available before and after convolution. -/
private theorem tendsto_transport_factor {g w : Cell d → ℝ} {C : ℝ}
    (hg : LocallyIntegrable g volume) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) (hw : Integrable w (torusVolume d)) :
    Tendsto (fun n => ∫ x, smoothSeq volume g n x * w x ∂torusVolume d)
      atTop (𝓝 (∫ x, g x * w x ∂torusVolume d)) := by
  have ht : ∀ᵐ x ∂torusVolume d, Tendsto (fun n => smoothSeq volume g n x) atTop (𝓝 (g x)) :=
    ae_restrict_of_ae (smoothSeq_ae hg)
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖w x‖)
    (fun n => (smoothSeq_smooth hg n).continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (hw.norm.const_mul C) (fun n => ae_of_all _ fun x => ?_)
    (ht.mono fun x hx => hx.mul_const (w x))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (smoothSeq_bound_of_ae hC hb n x) (norm_nonneg _)

/-- The product rule with only bounded first weak derivatives. -/
theorem bounded_transport_pairing {G : Fin d → Cell d → ℝ} {B C : ℝ}
    (hp : ∀ b : Fin d → ℤ, Function.Periodic r (fun j => (b j : ℝ)))
    (hm : Measurable r) (hmG : ∀ j, Measurable (G j))
    (hi : LocallyIntegrable r volume) (hiG : ∀ j, LocallyIntegrable (G j) volume)
    (hw : ∀ j, WeakPartial volume r (G j) (Pi.single j 1))
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : ∀ᵐ x ∂volume, ‖r x‖ ≤ B)
    (hg : ∀ j, ∀ᵐ x ∂volume, ‖G j x‖ ≤ C)
    (hv : ∀ j, Integrable (v j) (torusVolume d)) (hf : Integrable f (torusVolume d))
    (hd : ∀ φ, PeriodicTest φ → (∫ x, f x * φ x ∂torusVolume d) =
      -(∑ j, ∫ x, v j x * cellPartial j φ x ∂torusVolume d))
    {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) :
    (∑ j, ∫ x, (r x * v j x) * cellPartial j ψ x ∂torusVolume d) =
      -(∫ x, ((∑ j, v j x * G j x) + r x * f x) * ψ x ∂torusVolume d) := by
  have hA := tendsto_finset_sum Finset.univ fun j _ =>
    tendsto_transport_factor hi hB hr (test_mul_integrable (hψ.partial j) (hv j))
  have hdG := tendsto_finset_sum Finset.univ fun j _ =>
    tendsto_transport_factor (hiG j) hC (hg j) (test_mul_integrable hψ (hv j))
  have hF := tendsto_transport_factor hi hB hr (test_mul_integrable hψ hf)
  have hlim : (∑ j, ∫ x, r x * (cellPartial j ψ x * v j x) ∂torusVolume d) =
      -((∑ j, ∫ x, G j x * (ψ x * v j x) ∂torusVolume d) +
        ∫ x, r x * (ψ x * f x) ∂torusVolume d) := by
    refine tendsto_nhds_unique_of_eventuallyEq hA (hdG.add hF).neg (Eventually.of_forall fun n => ?_)
    have hn : PeriodicTest (smoothSeq volume r n) :=
      ⟨smoothSeq_smooth hi n, fun b => smoothSeq_periodic (hp b) n⟩
    have he (j : Fin d) : cellPartial j (smoothSeq volume r n) = smoothSeq volume (G j) n :=
      funext ((hw j).smoothSeq hi n)
    simpa only [he] using smooth_transport_pairing hv hd hn hψ
  have hit (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun x => G j x * (ψ x * v j x)) (torusVolume d) :=
    (test_mul_integrable hψ (hv j)).bdd_mul' (hmG j).aestronglyMeasurable
      (ae_restrict_of_ae (hg j))
  have hj : Integrable (fun x => r x * (ψ x * f x)) (torusVolume d) :=
    (test_mul_integrable hψ hf).bdd_mul' hm.aestronglyMeasurable
      (ae_restrict_of_ae hr)
  rw [← integral_finset_sum Finset.univ hit, ← integral_add (integrable_finset_sum _ hit) hj] at hlim
  simp only [add_mul, Finset.sum_mul]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hlim

/-- Testing the divergence of the product of a Sobolev density and an
integrable velocity requires only the scalar weak divergence identity. -/
theorem SpatialSobolev.transport_pairing (h : SpatialSobolev r D M)
    (hv : ∀ j, Integrable (v j) (torusVolume d)) (hf : Integrable f (torusVolume d))
    (hd : ∀ φ, PeriodicTest φ → (∫ x, f x * φ x ∂torusVolume d) =
      -(∑ j, ∫ x, v j x * cellPartial j φ x ∂torusVolume d))
    {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) :
    (∑ j, ∫ x, (r x * v j x) * cellPartial j ψ x ∂torusVolume d) =
      -(∫ x, ((∑ j, v j x * D.grad j x) + r x * f x) * ψ x ∂torusVolume d) := by
  exact bounded_transport_pairing h.density.periodic h.density.measurable
    (fun j => (h.grad j).measurable) h.density.local (fun j => (h.grad j).local)
    h.weak.1 (sobolevGradientBound_nonneg d M) (sobolevGradientBound_nonneg d M)
    (h.density.essential_bound h.grad h.weak.1) h.gradient hv hf hd hψ

end JabinWang
