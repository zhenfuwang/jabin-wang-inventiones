import JabinWang.TraceEstimate

/-!
# The reference equation and its coefficient after trace selection

The positive, continuous reference has the original distributional
convolution, all the original finite Sobolev bounds and the same
essential first-order size. No pointwise identification of the raw
input at an exceptional time is needed.
-/

namespace JabinWang
open MeasureTheory Set Filter ContinuousLinearMap

variable {d N : ℕ} {r v : ℝ → Cell d → ℝ} {t c s : ℝ}

/-- A continuous reference with the specified initial and space-time laws. -/
structure ReferenceVersion (r v : ℝ → Cell d → ℝ) (t c : ℝ) : Prop
    extends TraceReference v t c where
  initial : v 0 =ᵐ[volume] r 0
  agree : ∀ᵐ s ∂volume.restrict (Icc 0 t), v s =ᵐ[volume] r s

theorem TorusSobolevAt.congr {a b : Cell d → ℝ} {p : ENNReal} {M : ℝ}
    (h : TorusSobolevAt a p M) (hb : Measurable b)
    (hp : ∀ u : Fin d → ℤ, Function.Periodic b (fun j => (u j : ℝ)))
    (he : b =ᵐ[torusVolume d] a) : TorusSobolevAt b p M := by
  obtain ⟨ha, g, H, hg, hh⟩ := h
  refine ⟨⟨hb, hp, (memLp_congr_ae he).mpr ha.mem, ?_⟩, g, H, fun j => ⟨(hg j).1, ?_⟩, hh⟩
  · rw [eLpNorm_congr_ae he]
    exact ha.bound
  · intro ψ hψ
    exact ((hg j).2 ψ hψ).trans (congrArg Neg.neg
      (integral_congr_ae (he.symm.mul (ae_eq_refl _))))

theorem kernelConvolution_congr {ι : Type*} {a b : Cell d → ℝ} (κ : CellAction d ι)
    (he : a =ᵐ[volume] b) : ∀ i, kernelConvolution κ i a = kernelConvolution κ i b := by
  have hs : smoothSeq volume a = smoothSeq volume b := by
    funext n
    exact convolution_congr (lsmul ℝ ℝ) (ae_eq_refl _) he
  intro i
  unfold kernelConvolution
  rw [hs]

theorem canonicalGrad_congr (he : v s =ᵐ[volume] r s) :
    canonicalGrad v s = canonicalGrad r s := by
  funext j x
  have hh (n) : partialAverage v (Pi.single j 1) n s x =
      partialAverage r (Pi.single j 1) n s x :=
    integral_congr_ae (he.mul (ae_eq_refl _))
  simp only [canonicalGrad, partialVersion, hh]

namespace ReferenceVersion

theorem torus (h : ReferenceVersion r v t c) {S : Set ℝ} (ht : 0 ≤ t)
    (hr : TorusReference r t c S) : TorusReference v t c S := by
  have h0 := left_mem_Icc.mpr ht
  refine ⟨h.joint, h.periodic 0 h0, (h.density 0 h0).2, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ae_of_all _ (h.density s hs).1
  · intro p hp
    obtain ⟨M, hm, ha⟩ := hr.spatial p hp
    refine ⟨M, hm, ?_⟩
    filter_upwards [ha, h.agree, ae_restrict_mem measurableSet_Icc] with s hs he hst
    exact hs.congr (h.measurable hst) (h.periodic s hst) (ae_restrict_of_ae he)

theorem bound_iff (h : ReferenceVersion r v t c) (G : ℝ) :
    FirstOrderBound v (kernelFields 0 0 (canonicalGrad v) (canonicalHess v)) t G ↔
      FirstOrderBound r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t G := by
  apply eventually_congr
  filter_upwards [h.agree] with s hs
  apply eventually_congr
  filter_upwards [ae_restrict_of_ae hs] with x hx
  simp only [kernelFields, hx, canonicalGrad_congr hs]

theorem size (h : ReferenceVersion r v t c) : FirstOrder.size v t = FirstOrder.size r t := by
  unfold FirstOrder.size firstOrderSize
  exact congrArg sInf (Set.ext fun G => and_congr_right fun _ => h.bound_iff G)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d} {σ : ℝ}

/-- The flux equation still uses the original kernel acting directly on
the selected reference. -/
theorem equation (h : ReferenceVersion r v t c) (ht : 0 ≤ t)
    (heq : InteriorFluxEquation κ F r e σ t) : InteriorFluxEquation κ F v e σ t := by
  intro ψ hψ η hη
  have hpair {s} (he : v s =ᵐ[volume] r s) :
      (∫ x, v s x * ψ x ∂torusVolume d) = ∫ x, r s x * ψ x ∂torusVolume d :=
    integral_congr_ae ((show v s =ᵐ[torusVolume d] r s from ae_restrict_of_ae he).mul (ae_eq_refl ψ))
  refine Eq.trans ?_ ((heq _ hψ _ hη).trans (congrArg Neg.neg ?_))
  · apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [h.agree] with s hs
    rw [hpair hs, hpair h.initial]
  · apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [h.agree] with s hs
    have hv : torusVelocity κ F v e s = torusVelocity κ F r e s := by
      funext j x
      simp only [torusVelocity, kernelConvolution_congr κ hs]
    rw [hv]
    refine congrArg (· * η s) (Finset.sum_congr rfl fun j _ =>
      congrArg₂ (· + ·) (integral_congr_ae ?_) (congrArg (σ * ·) (integral_congr_ae ?_)))
    · filter_upwards [ae_restrict_of_ae hs] with x hx
      rw [hx]
    · filter_upwards [ae_restrict_of_ae hs] with x hx
      rw [hx]

theorem upper (h : ReferenceVersion r v t c) (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (σ σN : ℝ) :
    FirstOrder.upper ρ v κ f t σ σN c = FirstOrder.upper ρ r κ f t σ σN c := by
  unfold FirstOrder.upper FirstOrder.coefficient
  rw [h.size, particleEntropy_congr_reference _ h.initial]

end ReferenceVersion
end JabinWang
