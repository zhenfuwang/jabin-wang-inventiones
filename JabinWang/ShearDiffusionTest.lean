import JabinWang.ShearTransportCost
import JabinWang.TorusSobolevHessian
import JabinWang.CurvatureRates

/-!
# Diffusion against transverse probes at a chosen exponent
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

open FlowEnergy Inviscid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {u : ℝ × Cell d → ℝ}
  {P : Fin d → Cell d → ℝ} {F : Cell d → E}

/-- Only the action of the viscous term on one family of Fourier probes
is needed. In particular, no Hessian is required at zero viscosity. -/
def DiffusionTest (v : Cell d → ℝ) (i : Fin d) (σ q M : ℝ) : Prop :=
  ∀ z, PeriodicTest z → Transverse i z →
    -(M * moment q z) ≤ ∑ j, σ * ∫ x, v x *
      cellPartial j (cellPartial j (fun y => sine i y * z y)) x ∂torusVolume d

theorem DiffusionTest.zero (v : Cell d → ℝ) (i : Fin d) (q : ℝ) :
    DiffusionTest v i 0 q 0 := fun _ _ _ => by simp

theorem DiffusionTest.congr (h : DiffusionTest g i σ q M) (he : v =ᵐ[torusVolume d] g) :
    DiffusionTest v i σ q M := by
  intro z hz ht
  refine (h z hz ht).trans_eq (Finset.sum_congr rfl fun j _ => congrArg (σ * ·) ?_)
  exact integral_congr_ae (he.symm.mono fun _ hx => by simp only [hx])

theorem DiffusionTest.of_partial {H : Fin d → Cell d → ℝ}
    (hpq : p.HolderConjugate q) (h₁ : ∀ j, TorusPartial v (P j) j)
    (h₂ : ∀ j, TorusPartial (P j) (H j) j) (hi : ∀ j, MemLp (H j) (ENNReal.ofReal p) (torusVolume d))
    (hb : ∀ j, (eLpNorm (H j) (ENNReal.ofReal p) (torusVolume d)).toReal ≤ M)
    (i : Fin d) (σ : ℝ) : DiffusionTest v i σ q (d * (|σ| * M)) := by
  intro z hz _
  have hψ := (sine_test i).product hz
  have h (j) : -( |σ| * (M * moment q z)) ≤ σ *
      ∫ x, v x * cellPartial j (cellPartial j (fun y => sine i y * z y)) x ∂torusVolume d := by
    have ht := h₂ j _ hψ
    rw [h₁ j _ (hψ.partial j),neg_neg] at ht
    rw [← ht]
    exact (abs_le.mp ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (holder hpq (hi j) (hb j) hz i) (abs_nonneg σ)))).1
  simpa [mul_assoc] using (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)

theorem DiffusionTest.sobolev (hpq : p.HolderConjugate q)
    (hv : TorusSobolevAt v (ENNReal.ofReal p) M) (i : Fin d) (σ : ℝ) :
    DiffusionTest v i σ q (d * (|σ| * M)) := by
  obtain ⟨_,G,H,hg,hh⟩ := hv
  have he (j) : CellLpAt (H (finProdFinEquiv (j,j))) (ENNReal.ofReal p) M ∧
      TorusPartial (G j) (H (finProdFinEquiv (j,j))) j := by
    simpa only [Equiv.symm_apply_apply] using hh (finProdFinEquiv (j,j))
  exact of_partial hpq (fun j => (hg j).2) (fun j => (he j).2)
    (fun j => (he j).1.mem) (fun j => (he j).1.bound) i σ

theorem DiffusionTest.growth (hr : TorusReferenceData r T c)
    (hs : HessianSlope (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) T L)
    (hpq : p.HolderConjugate q) (i : Fin d) (σ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), DiffusionTest (r t) i σ q (d * (|σ| * (p * L))) := by
  obtain ⟨_,_,hu⟩ := hr.spatial
  filter_upwards [hu, hs p hpq.lt.le] with t ht hb
  have hw := ht.weak_hessian
  exact of_partial hpq hw.1.weak (fun j => (hw.2 j).weak j)
    (fun j => (hb (finProdFinEquiv (j,j))).1) (fun j => (hb (finProdFinEquiv (j,j))).2) i σ

end ShearRegularity

end JabinWang
