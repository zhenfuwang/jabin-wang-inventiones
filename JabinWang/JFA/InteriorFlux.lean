import JabinWang.JFA.VlasovReference

/-!
# Interior tests and the nonconservative kinetic equation

Both endpoint terms vanish for interior tests. The zero-mean transport
correction can then be removed slice by slice. Its integrability follows
from the full tested equation and the remaining terms.
-/

namespace JabinWang.JFA
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} [SigmaFinite m]
  {p : ℝ → Y → ℝ} {T σ : ℝ} {d : ℕ}

theorem interior_identity {F R Z : ℝ × Y → ℝ} {B : Fin d → ℝ × Y → ℝ}
    (hf : Integrable F (cylinder m T)) (hr : Integrable R (cylinder m T))
    (hb : ∀ i, Integrable (B i) (cylinder m T))
    (hz : ∀ᵐ s ∂volume.restrict (Icc 0 T), Vanishes m (fun y => Z (s,y)))
    (he : Vanishes (cylinder m T) (fun w => F w + Z w - (R w + σ * ∑ i, B i w))) :
    (∫ w, F w ∂cylinder m T) = (∫ w, R w ∂cylinder m T) +
      σ * ∑ i, ∫ w, B i w ∂cylinder m T := by
  have hs := integrable_finset_sum Finset.univ fun i _ => hb i
  have hi : Integrable Z (cylinder m T) := by
    refine ((he.integrable.add (hr.add (hs.const_mul σ))).sub hf).congr (ae_of_all _ fun w => ?_)
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  have h0 : (∫ w, Z w ∂cylinder m T) = 0 := by
    rw [cylinder,integral_prod _ hi]
    exact integral_eq_zero_of_ae (hz.mono fun _ h => h.zero)
  have hh := he.zero
  have hi' : Integrable (fun w => F w + Z w) (cylinder m T) := hf.add hi
  have hj' : Integrable (fun w => R w + σ * ∑ i, B i w) (cylinder m T) :=
    hr.add (hs.const_mul σ)
  rw [integral_sub hi' hj',integral_add hf hi,h0,add_zero,
    integral_add hr (hs.const_mul σ),integral_const_mul,integral_finset_sum _ (fun i _ => hb i)]
    at hh
  exact sub_eq_zero.mp hh

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : ℝ × Y → ℝ × Y} {c ψ : ℝ × Y → ℝ}

theorem WeakRule.interior (h : WeakRule m p T A c 1) (hp : DensityPath m p T)
    (hT : 0 ≤ T) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hu : tsupport ψ ⊆ Ioo 0 T ×ˢ (univ : Set Y)) :
    Vanishes (cylinder m T) (fun w => p w.1 w.2 * weakOp A c ψ w) := by
  obtain ⟨hi,he⟩ := h.tests ψ hd hs T (right_mem_Icc.mpr hT)
  have h0 (y : Y) : ψ (0,y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy => (lt_irrefl (0:ℝ)) (hu hy).1.1
  have h1 (y : Y) : ψ (T,y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy => (lt_irrefl T) (hu hy).1.2
  simp only [pairing,h0,h1,integral_zero,sub_zero,mul_zero] at he
  refine ⟨(density_integrable hp.measurable hp.nonneg _).mp hi,?_⟩
  rw [flow,density_integral hp.measurable hp.nonneg] at he
  exact he.symm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem velocity_expansion (e : OrthonormalBasis (Fin d) ℝ V)
    (L : Point V →L[ℝ] ℝ) (v : V) :
    (∑ j, ⟪e j,v⟫ * L (0,0,e j)) = L (0,0,v) := by
  let A : V →L[ℝ] Point V := (ContinuousLinearMap.inr ℝ ℝ (Phase V)).comp
    (ContinuousLinearMap.inr ℝ V V)
  have h := congrArg (L.comp A) (e.sum_repr' v)
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  exact h

theorem vlasov_expansion (e : OrthonormalBasis (Fin d) ℝ V)
    (q : ℝ → Phase V → ℝ) (X : Point V → V) (a S : ℝ → Phase V → V)
    (σ : ℝ) (φ : Point V → ℝ) (u : Point V) :
    q u.1 u.2 * weakOp ((single V).velocity (singleScore a) (singleScore S) σ)
      (fun _ => 0) φ u =
    q u.1 u.2 * fderiv ℝ φ u (1,0,0) +
      transportDiv q X (velocityGradient q S) a φ u -
      (transportTerm a X (velocityGradient q S) u * φ u +
        σ * ∑ i, ⟪e i,velocityGradient q S u⟫ * fderiv ℝ φ u (0,0,e i)) := by
  have he : (single V).velocity (singleScore a) (singleScore S) σ u =
      ((1:ℝ), (0:V), (0:V)) + (0,u.2.2,a u.1 u.2) - σ • (0,0,S u.1 u.2) := by
    simp [Coordinates.velocity,single,singleScore]
  have hv : ((0:ℝ),(0:V),velocityGradient q S u) = q u.1 u.2 • (0,0,S u.1 u.2) := by
    simp [velocityGradient]
  rw [weakOp,he,velocity_expansion,hv,map_sub,map_add,map_smul,map_smul]
  simp only [transportDiv,smul_eq_mul,zero_mul,add_zero]
  ring

end
end JabinWang.JFA
