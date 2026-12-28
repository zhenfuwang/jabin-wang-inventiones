import JabinWang.ShearFamily

/-!
# Propagation of chaos for admissible parallel shears
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

variable {m N : ℕ} {T σ c B C : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ} {κ : KernelDistribution (m+1)}
  {p : ∀ N, State N m → ℝ} {ρ : ∀ N, ℝ → State N m → ℝ}
  {w : ∀ N, Fin N → Slab N m → E}
  {r v : ℝ → Cell (m+1) → ℝ} {τ : ℕ → ℝ}

variable {e₀ : OrthonormalBasis (Fin (m+1)) ℝ E}

namespace Family

variable (h : Family p ρ w e₀ g κ T τ)
include h

theorem corollary1 (hσ : 0 < σ) (hc : 0 < c) (hk : NegSobolev κ)
    (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ (field e₀ g) r e₀ σ T)
    (hτ : Tendsto τ atTop (𝓝 σ))
    (hi : Tendsto (fun N => particleKL (torusVolume (m+1)) (p N) (r 0)) atTop (𝓝 0)) :
    ∃ v, InitialFamily p ρ r v e₀ (field e₀ g) 0 κ T σ c τ ∧
      Tendsto (fun N => intervalKL (ρ N) v T) atTop (𝓝 0) ∧
      ((∀ᶠ N in atTop, ExchangeableDensity (torusVolume (m+1)) (p N)) →
        ∀ j, 0 < j → Tendsto (fun N => intervalMarginalError j (ρ N) v T) atTop (𝓝 0)) := by
  obtain ⟨v,hv⟩ := h.compare hσ hc hk hd hF hr heq
  exact ⟨v,hv,hv.entropy_tendsto hτ hi,hv.chaos hτ hi⟩

theorem uniform (hσ : 0 < σ) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence (field e₀ g) 0 e₀) :
    ∃ v, InitialFamily p ρ (fun _ _ => 1) v e₀ (field e₀ g) 0 κ T σ 1 τ ∧
      EqOn v (fun _ _ => 1) (Icc 0 T) := by
  obtain ⟨v,hv⟩ := h.compare hσ one_pos hk hd hF (UniformReference.regular _ _)
    (UniformReference.compact h.time e₀ hk hd hF σ)
  exact ⟨v,hv,hv.eq_of_continuous h.time continuousOn_const hv.agree⟩

end Family

theorem uniform_interval (hv : EqOn v (fun _ _ => 1) (Icc 0 T))
    (q : ℝ → State N m → ℝ) :
    intervalKL q v T = intervalKL q (fun _ _ => 1) T ∧
      ∀ j, intervalMarginalError j q v T = intervalMarginalError j q (fun _ _ => 1) T := by
  constructor
  · exact iSup_congr fun s => iSup_congr fun hs => congrArg
      (particleKL (torusVolume (m+1)) (q s)) (hv hs)
  exact fun j => iSup_congr fun s => iSup_congr fun hs => congrArg
    (marginalError (torusVolume (m+1)) j (q s)) (hv hs)

theorem Family.uniform_chaos (h : Family p ρ w e₀ g κ T τ) (hσ : 0 < σ)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence (field e₀ g) 0 e₀) (hτ : Tendsto τ atTop (𝓝 σ))
    (hi : Tendsto (fun N => particleKL (torusVolume (m+1)) (p N) (fun _ => 1)) atTop (𝓝 0))
    (hs : ∀ᶠ N in atTop, ExchangeableDensity (torusVolume (m+1)) (p N)) :
    Tendsto (fun N => intervalKL (ρ N) (fun _ _ => 1) T) atTop (𝓝 0) ∧
      ∀ j, 0 < j → Tendsto (fun N => intervalMarginalError j (ρ N) (fun _ _ => 1) T)
        atTop (𝓝 0) := by
  obtain ⟨v,hv,he⟩ := h.uniform hσ hk hd hF
  exact ⟨(hv.entropy_tendsto hτ hi).congr'
    (Eventually.of_forall fun N => (uniform_interval he (ρ N)).1),
    fun j hj => (hv.chaos hτ hi hs j hj).congr'
      (Eventually.of_forall fun N => (uniform_interval he (ρ N)).2 j)⟩

end

end Shear

end JabinWang
