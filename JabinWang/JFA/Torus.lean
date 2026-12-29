import JabinWang.JFA.TorusTransfer
import JabinWang.JFA.TorusReduction

/-!
# JFA 2016 on a flat torus with an L∞ interaction kernel

All masses and essential kernel norms are computed in a fundamental
cell. The reference is given by the lifted second-order equation and
the comparison solution by its weak equation on the quotient. The
choice of the force at zero is immaterial for Theorems 1 and 2.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

variable [NoAtoms dx] {k : V → V} {t : ℝ} (hk : C.Kernel dx k)
  (hq : C.VlasovReference dx dv (convolutionForce k) e q X S σ T δ θ)

include hk hq

section Single
variable {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
  (h : C.VlasovData dx dv (convolutionForce k) e p U σ T)
include h

theorem theorem1_ae (ht : t ∈ Icc 0 T) :
    densityKL (C.phase dx dv) (p t) (q t) ≤
      ENNReal.ofReal (Real.exp ((32 * Real.exp 1 ^ 2 / δ) *
        (eLpNorm k ∞ (dx.restrict C.region)).toReal * (1 + Real.log θ) * t)) *
        densityKL (C.phase dx dv) (p 0) (q 0) := by
  obtain ⟨l,hl,_,hb⟩ := bounded_version hk.lift
  rw [← hk.norm_eq,← rate_eq]
  by_cases hf : densityKL (C.phase dx dv) (p 0) (q 0) = ∞
  · rw [hf,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact le_top
  obtain ⟨htf,hu⟩ := theorem1 hb ((hq.change_force hl.symm).strong hb) (h.change_force hl.symm) hf ht
  have he := ENNReal.ofReal_le_ofReal hu
  rwa [ENNReal.ofReal_toReal htf,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_toReal hf] at he

theorem uniqueness_ae (h0 : p 0 =ᵐ[C.phase dx dv] q 0) :
    ∀ t ∈ Icc 0 T, p t =ᵐ[C.phase dx dv] q t := by
  obtain ⟨l,hl,_,hb⟩ := bounded_version hk.lift
  exact fun _ ht => uniqueness hb ((hq.change_force hl.symm).strong hb)
    (h.change_force hl.symm) h0 ht

end Single

theorem theorem2_finite_ae {N : ℕ} {p : ℝ → (Fin N → Phase V) → ℝ}
    {U : ℝ → (Fin N → Phase V) → Fin N → V} (hn : 0 < N)
    (h : C.LiouvilleData dx dv (convolutionForce k) e p U σ T)
    (h0 : particleKL (C.phase dx dv) (p 0) (q 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    particleKL (C.phase dx dv) (p t) (q t) ≠ ∞ ∧
      (particleKL (C.phase dx dv) (p t) (q t)).toReal + 2 / N ≤
        Real.exp (rate (eLpNorm k ∞ (dx.restrict C.region)).toReal δ θ * t) *
        ((particleKL (C.phase dx dv) (p 0) (q 0)).toReal + 2 / N) := by
  obtain ⟨l,hl,hz,hb⟩ := bounded_version hk.lift
  have ha : σ = 0 ∨ 0 < σ := hq.diffusion.eq_or_lt.imp_left Eq.symm
  rw [← hk.norm_eq]
  simpa only [zero_div,add_zero] using theorem2_finite hb ((hq.change_force hl.symm).strong hb)
    hn (fun x => by rw [sub_self,hz]) (h.change_force hl.symm) ha
    (LossBound.equal hq.diffusion _ _ _ _) h0 ht

section Limit
variable {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
  {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}
  (h : ∀ᶠ N in atTop, C.LiouvilleData dx dv (convolutionForce k) e (p N) (U N) (τ N) T)
  (h0 : Tendsto (fun N => particleKL (C.phase dx dv) (p N 0) (q 0)) atTop (𝓝 0))
include h h0

theorem theorem2_ae (ht : Tendsto τ atTop (𝓝 σ))
    (hvan : σ = 0 → VanishingData (C.phase dx dv) p S T) :
    Chaos (C.phase dx dv) p q T := by
  obtain ⟨l,hl,hz,hb⟩ := bounded_version hk.lift
  exact theorem2 hb ((hq.change_force hl.symm).strong hb)
    (h.mono fun _ hN => hN.change_force hl.symm) (fun x => by rw [sub_self,hz]) ht h0 hvan

theorem theorem2_equal_ae (he : ∀ᶠ N in atTop, τ N = σ) :
    Chaos (C.phase dx dv) p q T := by
  obtain ⟨l,hl,hz,hb⟩ := bounded_version hk.lift
  exact theorem2_equal hb ((hq.change_force hl.symm).strong hb) (fun x => by rw [sub_self,hz])
    (h.mono fun _ hN => hN.change_force hl.symm) h0 he

end Limit

omit hq in
/-- Here the remainder includes the diagonal, with the zero convention. -/
theorem theorem3_ae {N : ℕ} {f : Phase V → ℝ} {A : Phase V → V} (hn : 0 < N)
    (hf : Density (C.phase dx dv) f) (hw : JointVelocity (C.phase dx dv) f A) (h0 : k 0 = 0)
    (hfin : lpRate (lawOfDensity (C.phase dx dv) f) (fun z => ‖A z‖) < ⊤)
    (hsmall : (eLpNorm k ∞ (dx.restrict C.region)).toReal *
      (lpRate (lawOfDensity (C.phase dx dv) f) (fun z => ‖A z‖)).toReal <
      1 / (8 * Real.exp 1 ^ 2)) :
    let μ := lawOfDensity (C.phase dx dv) f
    let r := ratio (eLpNorm k ∞ (dx.restrict C.region)).toReal (lpRate μ (fun z => ‖A z‖)).toReal
    let W := fun z : Fin N → Phase V => productDensity N f z *
      Real.exp |remainder μ Prod.fst (convolutionForce k) A z|
    Integrable W (iid (C.phase dx dv) N) ∧
      (∫ z, W z ∂iid (C.phase dx dv) N) ≤ 5 + 6 * (r / (1 - r ^ 2)) ^ 2 := by
  haveI := hf.probability
  have hπ : Measure.QuasiMeasurePreserving Prod.fst (lawOfDensity (C.phase dx dv) f) dx :=
    Measure.quasiMeasurePreserving_fst.mono_left
      ((withDensity_absolutelyContinuous _ _).trans (C.phase_ac dx dv))
  have hl := lpGrowth_of_rate hw.measurable.norm.aestronglyMeasurable hfin
  rw [← hk.norm_eq] at hsmall ⊢
  obtain ⟨hi,he⟩ := JFA.theorem3_ae hπ hn (hw.score_of_growth hf hl) hk.lift h0 hfin hsmall
  rw [← hf.tensor_law N, (hf.tensor N).weighted] at hi
  rw [← hf.tensor_law N, (hf.tensor N).integral] at he
  exact ⟨hi,he⟩

end
end JabinWang.JFA.TorusCell
