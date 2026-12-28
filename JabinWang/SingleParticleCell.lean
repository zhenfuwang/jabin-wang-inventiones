import JabinWang.InviscidLift
import JabinWang.Proposition1
import JabinWang.ComparisonTest

/-!
# The one-label configuration space and its volume
-/

namespace JabinWang

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace SingleParticle

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {f g : Cell d → ℝ}
  {ρ : ℝ → (Fin 1 → Cell d) → ℝ} {φ : ℝ × Cell d → ℝ}
  {σ T s : ℝ} {w : Fin 1 → ℝ × (Fin 1 → Cell d) → E}

/-- A singleton configuration records exactly one point of the cell. -/
def embed (x : Cell d) (_ : Fin 1) : Cell d := x

def point : (Fin 1 → Cell d) ≃ᵐ Cell d where
  toFun x := x 0
  invFun := embed
  left_inv x := by funext j; rw [Subsingleton.elim j 0]; rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := measurable_pi_lambda _ fun _ => measurable_id

theorem preserving (d : ℕ) :
    MeasurePreserving (point (d := d)) (jointVolume 1 d) (torusVolume d) :=
  measurePreserving_eval (fun _ : Fin 1 => torusVolume d) 0

theorem embed_preserving (d : ℕ) :
    MeasurePreserving (embed (d := d)) (torusVolume d) (jointVolume 1 d) :=
  (preserving d).symm point

theorem integral (G : (Fin 1 → Cell d) → ℝ) :
    (∫ x, G x ∂jointVolume 1 d) = ∫ x, G (embed x) ∂torusVolume d :=
  (((preserving d).symm point).integral_comp' G).symm

def density (ρ : ℝ → (Fin 1 → Cell d) → ℝ) (s : ℝ) (x : Cell d) : ℝ := ρ s (embed x)

theorem measurable (hρ : Measurable (Function.uncurry ρ)) :
    Measurable (Function.uncurry (density ρ)) :=
  hρ.comp (measurable_fst.prodMk ((embed_preserving d).measurable.comp measurable_snd))

theorem initial (hi : ρ 0 =ᵐ[jointVolume 1 d] (fun x => g (x 0))) :
    density ρ 0 =ᵐ[torusVolume d] g :=
  (embed_preserving d).quasiMeasurePreserving.ae hi

theorem mass (hm : (∫ x, ρ s x ∂jointVolume 1 d) = 1) :
    (∫ x, density ρ s x ∂torusVolume d) = 1 := (integral (ρ s)).symm.trans hm

/-- For one label the off-diagonal sum is empty before any limit,
even for a distributional interaction. -/
theorem interaction (μ : Measure (ℝ × (Fin 1 → Cell d))) (κ : KernelDistribution d)
    (e : Fin d → E) (ψ : ℝ × (Fin 1 → Cell d) → ℝ) :
    particleInteraction μ κ e ψ = 0 := by
  have h : limUnder atTop (fun _ : ℕ => (0 : ℝ)) = 0 := tendsto_const_nhds.limUnder_eq
  simp [particleInteraction, particleAction, pairRow, h]

theorem compact (hc : CompactTime T φ) : CompactTime T (movingSum 1 φ) := by
  obtain ⟨A,hA,hb,hc⟩ := hc
  exact ⟨A,hA,hb,fun s hs x => by simp [movingSum,hc s hs]⟩

end SingleParticle

end JabinWang
