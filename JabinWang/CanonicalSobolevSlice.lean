import JabinWang.TorusWeakHessian
import JabinWang.TorusRegularity

/-!
# One derivative family for arbitrary spatial exponents
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace SobolevTrace

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

/-- The density, canonical gradient and canonical Hessian on one slice.
The same witnesses work for all exponents and all choices of the bound. -/
structure Bounds (v : ℝ → Cell d → ℝ) (s : ℝ) (p : ℝ≥0∞) (M : ℝ) : Prop where
  value : CellLpAt (v s) p M
  gradient : ∀ j, CellLpAt (canonicalGrad v s j) p M
  hessian : ∀ k, CellLpAt (canonicalHess v s k) p M
  first : ∀ j, TorusPartial (v s) (canonicalGrad v s j) j
  second : ∀ k, let a := finProdFinEquiv.symm k
    TorusPartial (canonicalGrad v s a.1) (canonicalHess v s k) a.2

theorem Bounds.sobolev (h : Bounds v s p M) : TorusSobolevAt (v s) p M :=
  ⟨h.value, canonicalGrad v s, canonicalHess v s, fun j => ⟨h.gradient j, h.first j⟩,
    fun k => ⟨h.hessian k, h.second k⟩⟩

private theorem replace (h : CellLpAt u p M) (hm : Measurable w)
    (hw : ∀ b : Fin d → ℤ, Function.Periodic w (fun j => (b j : ℝ)))
    (he : w =ᵐ[volume] u) : CellLpAt w p M := by
  have he' : w =ᵐ[torusVolume d] u := ae_restrict_of_ae he
  exact ⟨hm, hw, (memLp_congr_ae he').mpr h.mem,
    by rw [eLpNorm_congr_ae he']; exact h.bound⟩

/-- Canonicalization preserves the bound without any change in constants. -/
theorem bounds (hm : Measurable (Function.uncurry v)) (hp : 1 ≤ p)
    (h : TorusSobolevAt (v s) p M) : Bounds v s p M := by
  obtain ⟨hf, g, H, hg, hH⟩ := h
  let R := fun (i j : Fin d) => H (finProdFinEquiv (i,j))
  have hr (i j) : CellLpAt (R i j) p M ∧ TorusPartial (g i) (R i j) j := by
    simpa only [R, Equiv.symm_apply_apply] using hH (finProdFinEquiv (i,j))
  have hw : TorusWeakHessian (v s) g R :=
    ⟨⟨hf.periodic, hf.mem.integrable hp, fun j => (hg j).1.periodic,
      fun j => (hg j).1.mem.integrable hp, fun j => (hg j).2⟩,
      fun i => ⟨(hg i).1.periodic, (hg i).1.mem.integrable hp,
        fun j => (hr i j).1.periodic, fun j => (hr i j).1.mem.integrable hp,
        fun j => (hr i j).2⟩⟩
  have hc := hw.canonical
  have htime : Measurable (fun x : Cell d => (s,x)) := measurable_prodMk_left
  refine ⟨hf, fun j => ?_, fun k => ?_, hc.gradient.weak, fun k => ?_⟩
  · have hm' := (canonicalGrad_measurable hm j).comp htime
    change Measurable (canonicalGrad v s j) at hm'
    exact replace (hg j).1 hm'
      (hc.gradient.periodic_grad j) (SingularFlow.canonical_gradient hw.gradient j)
  · obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : (Fin d × Fin d) ≃ Fin (d*d)).surjective k
    have hm' := (canonicalHess_measurable hm (finProdFinEquiv (i,j))).comp htime
    change Measurable (hessianRows v s i j) at hm'
    exact replace (hr i j).1 hm'
      ((hc.rows i).periodic_grad j) (hw.hessian_ae i j)
  · obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : (Fin d × Fin d) ≃ Fin (d*d)).surjective k
    simp only [Equiv.symm_apply_apply]
    exact (hc.rows i).weak j

end SobolevTrace

end JabinWang
