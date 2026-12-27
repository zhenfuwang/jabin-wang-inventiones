import JabinWang.Proposition1
import JabinWang.EssentialCluster
import JabinWang.Theorem1Definition2

/-!
# Transport of entropy bounds to an existing weakly continuous law
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ}

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {v z : ℝ → Cell d → ℝ} {A B : ℝ → ℝ}

theorem particleEntropy_congr_law {q : (Fin N → Cell d) → ℝ}
    (a : Cell d → ℝ) (hp : p =ᵐ[Measure.pi fun _ => torusVolume d] q) :
    particleEntropy (torusVolume d) p a = particleEntropy (torusVolume d) q a := by
  apply congrArg (· / (N : ℝ))
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [hx]

/-- A law realizing its own essential limits needs no further changes of
representative when a comparison produces a new entropy bound. -/
theorem ClosedTraces.self_of_jointLimit (h : ClosedTraces ρ q v T B) (hc : ClosedTraces ρ ρ z T A)
    (hj : JointLimit ρ ρ T) : ClosedTraces ρ ρ v T B := by
  have he (s) (hs : s ∈ Icc 0 T) : q s =ᵐ[Measure.pi fun _ => torusVolume d] ρ s :=
    h.eq_of_limit hs hj.measurable.of_uncurry_left (hj.nonneg s) (hj.mass s hs)
      (fun φ hφ => hj.limit s hs φ hφ.1.continuous.measurable hφ.2.2)
  refine ⟨hc.toInteriorJoint,hc.measurable,hc.nonneg,hc.mass,hc.terminal,?_,
    fun s hs => (h.estimate s hs).congr (he s hs) (ae_eq_refl _)⟩
  intro s hs b hb
  have hb' := hb.trans_eq (particleEntropy_congr_law (v s) (he s hs).symm)
  filter_upwards [h.lsc s hs b hb', self_mem_nhdsWithin] with u hu hs'
  exact hu.trans_eq (particleEntropy_congr_law (v u) (he u hs'))

end JabinWang
