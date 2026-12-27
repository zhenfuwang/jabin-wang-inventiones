import JabinWang.EntropyRate
import JabinWang.EssentialCluster

/-!
# Time bounds for the selected relative entropy

Lower semicontinuity prevents an upward spike, including at the
terminal cluster. The envelope B used to construct the traces
need not be the best available upper bound.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal

variable {d N : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {t c : ℝ} {B G : ℝ → ℝ}

/-- Any continuous majorant for the original laws transfers to all
times for the selected laws. The choice of traces is independent of G. -/
theorem ClosedTraces.transfer (h : ClosedTraces ρ q v t B)
    (ht : 0 < t) (hn : 0 < N) (hv : ReferenceVersion r v t c)
    (hc : ContinuousOn G (Icc 0 t))
    (ha : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleKL (torusVolume d) (ρ s) (r s) ≤ ENNReal.ofReal (G s)) :
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤ ENNReal.ofReal (G s) := by
  have he : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleEntropy (torusVolume d) (q s) (v s) ≤ max (G s) 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hv.agree, h.agree, ha] with s hs hr hp hb
    rw [← (particleKL_formula hn (ae_of_all _ (h.nonneg s)) (h.mass s hs)
      (ae_of_all _ (hv.pos hs)) (hv.density s hs).2).2,
      particleKL_congr hp (show v s =ᵐ[torusVolume d] r s from ae_restrict_of_ae hr)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq ENNReal.toReal_ofReal'
  intro s hs
  have hh : EntropyAt (q s) (v s) (max (G s) 0) :=
    ⟨(h.estimate s hs).integrable, le_of_ae_le_Icc ht h.lsc (hc.sup (continuousOn_const (c := 0))) he s hs⟩
  simpa using hh.kl hn hv.toTraceReference hs (ae_of_all _ (h.nonneg s)) (h.mass s hs)

/-- The selected supremum is exactly the essential supremum. -/
theorem ClosedTraces.intervalKL_eq (h : ClosedTraces ρ q v t B)
    (ht : 0 < t) (hn : 0 < N) (hv : ReferenceVersion r v t c) (hq : ParticleVersion ρ q t) :
    intervalKL q v t = essentialKL ρ r t := by
  refine le_antisymm ?_ (essentialKL_le_intervalKL hv hq)
  by_cases htop : essentialKL ρ r t = ∞
  · rw [htop]
    exact le_top
  refine iSup₂_le ?_
  conv_rhs => rw [← ENNReal.ofReal_toReal htop]
  refine h.transfer ht hn hv continuousOn_const ?_
  simp only [ENNReal.ofReal_toReal htop]
  exact ENNReal.ae_le_essSup _

end JabinWang
