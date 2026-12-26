import JabinWang.TorusWeight
import JabinWang.TorusMollifier
import JabinWang.TorusClip
import JabinWang.PairAction

/-!
# Ordinary pair integrals for integrable kernels

The distribution and its divergence can be handled independently. For
either one the intrinsic limit agrees with the ordinary weighted pair
integral if the latter is absolutely convergent. No uniform bound on
the kernel or on the weighted displacement density is needed.
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped Topology ENNReal

variable {d N : ℕ} {ι : Type*} {κ : CellAction d ι} {a : ι} {k p : Cell d → ℝ}

/-- A component of a distribution given by a periodic L¹ function. -/
structure KernelDensity (κ : CellAction d ι) (a : ι) (k : Cell d → ℝ) : Prop where
  measurable : Measurable k
  periodic : ∀ u : Fin d → ℤ, Function.Periodic k (fun j => (u j : ℝ))
  integrable : Integrable k (torusVolume d)
  action : ∀ φ, PeriodicTest φ → κ a φ = ∫ x, k x * φ x ∂torusVolume d

theorem KernelDensity.tendsto_action (h : KernelDensity κ a k) (hκ : NegSobolev κ)
    (hp : ∀ u : Fin d → ℤ, Function.Periodic p (fun j => (u j : ℝ)))
    (hi : Integrable p (torusVolume d)) {G : Fin d → Cell d → ℝ}
    (hg : ∀ j, LocallyIntegrable (G j) volume)
    (hw : ∀ j, WeakPartial volume p (G j) (Pi.single j 1))
    (hprod : Integrable (fun x => p x * k x) (torusVolume d)) :
    Tendsto (fun n => κ a (smoothSeq volume p n)) atTop
      (𝓝 (∫ x, p x * k x ∂torusVolume d)) := by
  obtain ⟨B, _, V, hV, hb⟩ := hκ
  have hv (j) : MemLp (V a j) ∞ (torusVolume d) :=
    memLp_top_of_bound (hb a j).1.aestronglyMeasurable B (hb a j).2.2
  have he (φ) (hφ : PeriodicTest φ) := (h.action φ hφ).symm.trans (hV a φ hφ)
  rw [torus_L1_parts hp hi hg hw hv h.integrable he hprod]
  have hl := periodic_locallyIntegrable hp hi
  have hs (n) : PeriodicTest (smoothSeq volume p n) :=
    ⟨smoothSeq_smooth hl n, fun b => smoothSeq_periodic (hp b) n⟩
  have ht (j) := ((smoothSeq_torus_L1 (hg j)).smul_of_bounded (hv j)).integral
  refine (tendsto_finset_sum univ fun j _ => ht j).neg.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [hV a _ (hs n)]
  simp only [smul_eq_mul, Pi.mul_apply, cellPartial, fun j => (hw j).smoothSeq hl]

theorem KernelDensity.tendsto_weighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Cell d} {b : Ω → ℝ} {H : Fin d → Ω → ℝ}
    (h : KernelDensity κ a k) (hκ : NegSobolev κ) (hx : Measurable X)
    (ha : ∀ {P : Cell d → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ z ∂μ, P (X z))
    (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ j ψ, PeriodicTest ψ →
      (∫ z, b z * cellPartial j ψ (X z) ∂μ) = -(∫ z, H j z * ψ (X z) ∂μ))
    (hi : Integrable (fun z => b z * k (X z)) μ) :
    Tendsto (fun n => ∫ z, b z * regularizedAction κ a n (X z) ∂μ) atTop
      (𝓝 (∫ z, b z * k (X z) ∂μ)) := by
  obtain ⟨p, hp⟩ := exists_torusWeight hx ha hb
  choose G hg using fun j => exists_torusWeight hx ha (hH j)
  have hgl (j) := periodic_locallyIntegrable (hg j).periodic (hg j).integrable
  have hw' (j) := (hp.partial (hg j) hx hb (hH j) (hw j)).weak_L1
    hp.periodic hp.integrable (hg j).periodic (hg j).integrable
  obtain ⟨hint, he⟩ := hp.eval h.measurable h.periodic hi
  rw [← he]
  refine (h.tendsto_action hκ hp.periodic hp.integrable hgl hw' hint).congr'
    (Eventually.of_forall fun n => ?_)
  have hs (f : Cell d → ℝ) (hf : ∀ u : Fin d → ℤ, Function.Periodic f (fun j => (u j : ℝ)))
      (hi : Integrable f (torusVolume d)) : PeriodicTest (smoothSeq volume f n) :=
    ⟨smoothSeq_smooth (periodic_locallyIntegrable hf hi) n, fun u => smoothSeq_periodic (hf u) n⟩
  dsimp only
  rw [h.action _ (hs p hp.periodic hp.integrable),
    smoothSeq_torus_swap h.integrable h.periodic hp.integrable hp.periodic,
    hp.test hx hb (hs k h.periodic h.integrable),
    regularizedAction_of_integrable h.action h.integrable h.periodic]

variable {μ : Measure (ℝ × (Fin N → Cell d))}
  {b : ℝ × (Fin N → Cell d) → ℝ} {H : Fin d → ℝ × (Fin N → Cell d) → ℝ}

/-- Absolute convergence only involves distinct particles. -/
def PairIntegrable (μ : Measure (ℝ × (Fin N → Cell d))) (i : Fin N)
    (b : ℝ × (Fin N → Cell d) → ℝ) (k : Cell d → ℝ) : Prop :=
  ∀ l, i ≠ l → Integrable (fun z => b z * k (z.2 i - z.2 l)) μ

theorem KernelDensity.tendsto_pairRow (h : KernelDensity κ a k) (hκ : NegSobolev κ)
    (hac : RelativeAC μ) (i : Fin N) (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j))
    (hi : PairIntegrable μ i b k) :
    Tendsto (fun n => pairRow μ i b (regularizedAction κ a n)) atTop (𝓝 (pairRow μ i b k)) := by
  unfold pairRow
  refine (tendsto_finset_sum (univ.erase i) fun l hl => ?_).div_const (N : ℝ)
  have hil := (mem_erase.mp hl).1.symm
  let X := fun z : ℝ × (Fin N → Cell d) => z.2 i - z.2 l
  have hx : Measurable X := by unfold X; fun_prop
  exact h.tendsto_weighted (μ := μ) (b := b) (H := H) hκ hx (hac i l hil) hb hH
    (hw l hil) (hi l hil)

theorem KernelDensity.particleAction_eq (h : KernelDensity κ a k) (hκ : NegSobolev κ)
    (hac : RelativeAC μ) (i : Fin N) (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j))
    (hi : PairIntegrable μ i b k) :
    particleAction μ κ a i b = pairRow μ i b k :=
  (h.tendsto_pairRow hκ hac i hb hH hw hi).limUnder_eq

end JabinWang
