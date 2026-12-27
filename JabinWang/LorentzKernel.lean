import JabinWang.Proposition2
import JabinWang.DivergenceFreeKernel

/-!
# Weak Lᵈ kernels and their divergences

A tail bound for the distributional divergence gives the second
potential by Proposition 2. The zero mean of the divergence follows
by testing with one. No mean or integrability hypothesis on the
divergence needs to be added.
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ} {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ} {B L : ℝ}

/-- Periodic weak Lᵈ velocity and a weak Lᵈ density for its divergence. -/
structure LorentzKernel (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (B L : ℝ) : Prop where
  velocity : ∀ i, LorentzBound (torusVolume d) d (K i) B
  mean : ∀ i, (∫ x, K i x ∂torusVolume d) = 0
  periodic : ∀ i, ∀ b : Fin d → ℤ, Function.Periodic (K i) (fun j => (b j : ℝ))
  divergence : LorentzBound (torusVolume d) d D L
  div_periodic : ∀ b : Fin d → ℤ, Function.Periodic D (fun j => (b j : ℝ))
  parts : ∀ φ, PeriodicTest φ → kernelDiv (functionKernel K) () φ =
    ∫ x, D x * φ x ∂torusVolume d

namespace LorentzKernel
variable (h : LorentzKernel K D B L)

include h

theorem div_mean : (∫ x, D x ∂torusVolume d) = 0 := by
  have he := h.parts (fun _ => 1) ⟨contDiff_const, fun _ _ => rfl⟩
  simpa [kernelDiv, functionKernel, cellPartial] using he.symm

theorem integrable (hd : 1 < d) : IntegrableKernel K D :=
  ⟨fun i => (h.velocity i).measurable, h.periodic, fun i => (h.velocity i).integrable hd,
    h.divergence.measurable, h.div_periodic, h.divergence.integrable hd, h.parts⟩

theorem size (hd : 1 < d) : PotentialSize (functionKernel K) (lorentzCost d B) :=
  proposition2_bound hd (h.velocity ⟨0, by omega⟩).pos.le h.velocity h.mean

theorem div_size (hd : 1 < d) : PotentialSize (kernelDiv (functionKernel K)) (lorentzCost d L) := by
  obtain ⟨hL, V, hV, hb⟩ := proposition2_bound (k := fun _ : Unit => D) hd
    h.divergence.pos.le (fun _ => h.divergence) (fun _ => h.div_mean)
  refine ⟨hL, V, ?_, hb⟩
  rintro ⟨⟩ φ hφ
  exact (h.parts φ hφ).trans (hV () φ hφ)

theorem norm_le (hd : 1 < d) :
    kernelNorm (functionKernel K) ≤ lorentzCost d B + lorentzCost d L :=
  add_le_add (h.size hd).norm_le (h.div_size hd).norm_le

theorem mem (hd : 1 < d) : NegSobolev (functionKernel K) := ⟨_, h.size hd⟩

theorem div_mem (hd : 1 < d) : NegSobolev (kernelDiv (functionKernel K)) := ⟨_, h.div_size hd⟩

omit h in
theorem of_divergenceFree (hv : ∀ i, LorentzBound (torusVolume d) d (K i) B)
    (hm : ∀ i, (∫ x, K i x ∂torusVolume d) = 0)
    (hp : ∀ i, ∀ b : Fin d → ℤ, Function.Periodic (K i) (fun j => (b j : ℝ)))
    (hs : DivergenceFreeKernel (functionKernel K)) : LorentzKernel K 0 B 1 := by
  refine ⟨hv, hm, hp, ⟨zero_lt_one, measurable_const, fun t ht => ?_⟩,
    fun _ _ => rfl, fun φ hφ => ?_⟩
  · simp [ht.not_ge]
    positivity
  · simpa using hs φ hφ

end LorentzKernel
end JabinWang
