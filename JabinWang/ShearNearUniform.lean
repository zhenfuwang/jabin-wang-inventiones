import JabinWang.ShearLabelCost
import JabinWang.ShearExponentialCost
import JabinWang.JointPinsker

/-!
# Exchangeable tests as close to the uniform product as prescribed
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

open EntropyTests

variable {a b : ℝ}

/-- Exchangeable densities in a prescribed small entropy neighborhood,
with a uniform positive lower bound. -/
structure NearUniform (p : State N m → ℝ) (a : ℝ) : Prop where
  measurable : Measurable p
  lower : ∀ x, (1+a)⁻¹ ≤ p x
  symmetric : ExchangeableDensity (torusVolume (m+1)) p
  finite : FiniteEntropyDensity (base N m) p
  entropy : absoluteKL (base N m) p ≤ ENNReal.ofReal (4*a)

/-- Without an exponential moment there is a single transverse bias
for all particle counts, however small the prescribed tolerance.
Every label has infinite cost, while total entropy tends to zero. -/
theorem exceptional_labels (hm : 1 < m) (hi : Integrable g (torusVolume m))
    (h : ¬ ExponentialCost g) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ u : Cell m → ℝ,
      Tendsto (fun N => absoluteKL (base N m) (labelDensity N u)) atTop (𝓝 0) ∧
      Tendsto (fun N => eLpNorm (labelDensity N u - fun _ => (1:ℝ)) 1 (base N m)) atTop (𝓝 0) ∧
      ∀ N, 0 < N → NearUniform (labelDensity N u) a ∧
        ∀ i : Fin N, ¬ Integrable
          (fun x => labelDensity N u x * cost g (observe i x)) (base N m) := by
  obtain ⟨u,hu,hl,hf,hk,hb⟩ := exceptional_cost hm hi h ha ha'
  have hn (y) : 0 ≤ u y := le_trans (by positivity) (hl y)
  obtain ⟨hv,he⟩ := transverse_entropy hu hn hf
  let v := fun x => u (transverse x)
  have hvm : Measurable v := hu.comp (transverse_preserving m).measurable
  have hvn (x) : 0 ≤ v x := hn _
  refine ⟨u,RandomLabel.total_tendsto hvm hvn hv,RandomLabel.joint hvm hvn hv,fun N hN => ?_⟩
  have hx := randomLabel_entropy hN hvm hvn hv
  exact ⟨⟨randomLabel_measurable _ hvm,label_lower hN hl,randomLabel_exchangeable _ _ _,hx.1,
    hx.2.trans (he.trans_le hk)⟩,fun i he => hb (label_cost hi hu hn i he)⟩

theorem exponential_iff_near (hm : 1 < m) (hN : 0 < N) (hi : Integrable g (torusVolume m))
    (ha : 0 < a) (ha' : a ≤ 1) :
    ExponentialCost g ↔ ∀ p : State N m → ℝ, NearUniform p a → FiniteCost p g := by
  refine ⟨fun h _ hp => h.finite hi hp.finite,fun h => ?_⟩
  by_contra he
  obtain ⟨u,_,_,hu⟩ := exceptional_labels hm hi he ha ha'
  exact (hu N hN).2 ⟨0,hN⟩ (h _ (hu N hN).1 _)

theorem exponential_iff_all (hm : 1 < m) (hN : 0 < N) (hi : Integrable g (torusVolume m)) :
    ExponentialCost g ↔
      ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p → FiniteCost p g :=
  ⟨fun h _ hp => h.finite hi hp,fun h => (exponential_iff_near hm hN hi one_pos le_rfl).mpr
    fun p hp => h p hp.finite⟩

end Shear

end

end JabinWang
