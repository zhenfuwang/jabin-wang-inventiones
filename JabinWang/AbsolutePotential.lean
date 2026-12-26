import JabinWang.IntegrableKernel
import JabinWang.EntropyDual
import JabinWang.WeakLogChain

/-!
# An absolute integrability criterion for particle interactions

Suppose |k| is a constant plus the divergence of a bounded field. Test
this identity against mollifications of the displacement density. The
resulting integrals converge by strong L¹ convergence of the density
and its weak derivatives. Positivity of the mollifier and Fatou's lemma
then give integrability of k against the original displacement law.
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped Topology ENNReal

variable {d : ℕ} {k p : Cell d → ℝ}

/-- Only the centered absolute value of the kernel needs a bounded
divergence potential. Testing with one fixes c as the mean of |k|. -/
def AbsolutePotential (k : Cell d → ℝ) : Prop :=
  ∃ (c : ℝ) (V : Fin d → Cell d → ℝ), (∀ j, MemLp (V j) ∞ (torusVolume d)) ∧
    ∀ φ, PeriodicTest φ → (∫ x, |k x| * φ x ∂torusVolume d) =
      c * (∫ x, φ x ∂torusVolume d) - ∑ j, ∫ x, V j x * cellPartial j φ x ∂torusVolume d

private theorem AbsolutePotential.bounded (h : AbsolutePotential k)
    (hk : Integrable k (torusVolume d))
    (hk' : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ)))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic p (fun i => (b i : ℝ)))
    (hi : Integrable p (torusVolume d)) {G : Fin d → Cell d → ℝ}
    (hg : ∀ j, LocallyIntegrable (G j) volume)
    (hw : ∀ j, WeakPartial volume p (G j) (Pi.single j 1)) :
    ∃ B, ∀ n, (∫ x, p x * smoothSeq volume (fun y => |k y|) n x ∂torusVolume d) ≤ B := by
  obtain ⟨c, V, hV, he⟩ := h
  have hl := periodic_locallyIntegrable hp hi
  have hs (n) : PeriodicTest (smoothSeq volume p n) :=
    ⟨smoothSeq_smooth hl n, fun b => smoothSeq_periodic (hp b) n⟩
  have ha (b : Fin d → ℤ) : Function.Periodic (fun y => |k y|) (fun i => (b i : ℝ)) :=
    fun y => congrArg abs (hk' b y)
  have ht (j) := ((smoothSeq_torus_L1 (hg j)).smul_of_bounded (hV j)).integral
  obtain ⟨B, hB⟩ := (((smoothSeq_torus_L1 hl).integral.const_mul c).sub
    (tendsto_finset_sum univ fun j _ => ht j)).bddAbove_range
  refine ⟨B, fun n => ?_⟩
  rw [smoothSeq_torus_swap hi hp hk.abs ha, he _ (hs n)]
  apply hB
  refine ⟨n, ?_⟩
  simp only [smul_eq_mul, Pi.mul_apply, cellPartial, fun j => (hw j).smoothSeq hl]

theorem AbsolutePotential.integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → Cell d} {H : Fin d → Ω → ℝ}
    (h : AbsolutePotential k) (hm : Measurable k) (hk : Integrable k (torusVolume d))
    (hk' : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ)))
    (hx : Measurable X)
    (ha : ∀ {P : Cell d → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ z ∂μ, P (X z))
    (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ j ψ, PeriodicTest ψ →
      (∫ z, (1 : ℝ) * cellPartial j ψ (X z) ∂μ) = -(∫ z, H j z * ψ (X z) ∂μ)) :
    Integrable (fun z => k (X z)) μ := by
  have hb : Integrable (fun _ => (1 : ℝ)) μ := integrable_const _
  obtain ⟨p, hp⟩ := exists_torusWeight hx ha hb
  choose G hg using fun j => exists_torusWeight hx ha (hH j)
  have hgl (j) := periodic_locallyIntegrable (hg j).periodic (hg j).integrable
  have hw' (j) := (hp.partial (hg j) hx hb (hH j) (hw j)).weak_L1
    hp.periodic hp.integrable (hg j).periodic (hg j).integrable
  obtain ⟨B, hB⟩ := h.bounded hk hk' hp.periodic hp.integrable hgl hw'
  let g := fun y => |k y|
  have hg' (b : Fin d → ℤ) : Function.Periodic g (fun i => (b i : ℝ)) :=
    fun y => congrArg abs (hk' b y)
  have hl := periodic_locallyIntegrable hg' hk.abs
  have ht (n) : PeriodicTest (smoothSeq volume g n) :=
    ⟨smoothSeq_smooth hl n, fun b => smoothSeq_periodic (hg' b) n⟩
  have hi (n) : Integrable (fun z => smoothSeq volume g n (X z)) μ := by
    obtain ⟨C, hC⟩ := (ht n).bounded
    exact Integrable.of_bound (((ht n).1.continuous.measurable.comp hx).aestronglyMeasurable)
      C (ae_of_all _ fun _ => hC _)
  have hn (n) : 0 ≤ᵐ[μ] fun z => smoothSeq volume g n (X z) :=
    ae_of_all _ fun _ => le_smoothSeq hl (fun y => abs_nonneg (k y)) _ _
  have hu (n) : (∫ z, smoothSeq volume g n (X z) ∂μ) ≤ B := by
    simpa only [g, hp.test hx hb (ht n), one_mul] using hB n
  have hf := (fatou_bound hi hn (continuous_abs.measurable.comp (hm.comp hx)) (ha (smoothSeq_ae hl)) hu).1
  exact (integrable_norm_iff (hm.comp hx).aestronglyMeasurable).mp hf

end JabinWang
