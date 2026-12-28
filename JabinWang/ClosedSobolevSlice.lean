import JabinWang.TraceCellLimits
import JabinWang.CanonicalSobolevSlice
import JabinWang.CellMomentCluster

/-!
# Passing both weak derivative identities to an arbitrary time
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace SobolevTrace

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

private def PairLimit (U : Ultrafilter ℕ) (f : ℕ → Cell d → ℝ) (g : Cell d → ℝ) : Prop :=
  ∀ ψ, PeriodicTest ψ → Tendsto (fun n => ∫ x, f n x * ψ x ∂torusVolume d) (U : Filter ℕ)
    (𝓝 (∫ x, g x * ψ x ∂torusVolume d))

private theorem PairLimit.partial {U : Ultrafilter ℕ} {f g : ℕ → Cell d → ℝ} {j : Fin d}
    (hf : PairLimit U f u) (hg : PairLimit U g w) (h : ∀ n, TorusPartial (f n) (g n) j) :
    TorusPartial u w j := by
  intro ψ hψ
  exact tendsto_nhds_unique_of_eventuallyEq (hg ψ hψ) (hf _ (hψ.partial j)).neg
    (Eventually.of_forall fun n => h n ψ hψ)

private theorem value (hv : TraceReference v T c) (hs : s ∈ Icc 0 T)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc 0 T) (hl : Tendsto t atTop (𝓝 s))
    (hM : 0 ≤ M) (h : ∀ n, CellLpAt (v (t n)) p M) : CellLpAt (v s) p M := by
  have ha (n) : eLpNorm (v (t n)) p (torusVolume d) ≤ ENNReal.ofReal M :=
    (ENNReal.le_ofReal_iff_toReal_le (h n).mem.eLpNorm_ne_top hM).mpr (h n).bound
  have hb := bound_of_tendsto (f := fun n => v (t n)) (g := v s)
    (fun n => (h n).mem.1) ha (ae_of_all _ (at_point hv hs ht hl))
  have hm := hv.measurable hs
  exact ⟨hm, hv.periodic s hs, ⟨hm.aestronglyMeasurable, hb.trans_lt ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_le_of_le_ofReal hM hb⟩

/-- Closure of the W^{2,p} bound under convergence of times. The auxiliary
L² bound supplies weak compactness even when the target exponent is one. -/
theorem closed (hv : TraceReference v T c) (hs : s ∈ Icc 0 T)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc 0 T) (hl : Tendsto t atTop (𝓝 s))
    (hp : 1 ≤ p) (hM : 0 ≤ M) (h : ∀ n, Bounds v (t n) p M)
    (h₂ : ∀ n, Bounds v (t n) 2 L) : Bounds v s p M := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hval : PairLimit U (fun n => v (t n)) (v s) :=
    fun _ hψ => (testing hv hs ht hl hψ).mono_left (Ultrafilter.of_le _)
  have hg (j : Fin d) : ∃ g, CellLpAt g p M ∧
      PairLimit U (fun n => canonicalGrad v (t n) j) g :=
    cluster U hp hM (fun n => (h n).gradient j) (fun n => (h₂ n).gradient j)
  have hh (k : Fin (d*d)) : ∃ H, CellLpAt H p M ∧
      PairLimit U (fun n => canonicalHess v (t n) k) H :=
    cluster U hp hM (fun n => (h n).hessian k) (fun n => (h₂ n).hessian k)
  choose g gb gl using hg
  choose H Hb Hl using hh
  apply bounds hv.joint hp
  refine ⟨value hv hs ht hl hM (fun n => (h n).value), g, H,
    fun j => ⟨gb j, hval.partial (gl j) fun n => (h n).first j⟩, fun k => ⟨Hb k, ?_⟩⟩
  exact (gl _).partial (Hl k) fun n => (h n).second k

end SobolevTrace

end JabinWang
