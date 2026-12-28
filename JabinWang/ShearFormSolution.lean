import JabinWang.ShearFormLift
import JabinWang.FormEstimate
import JabinWang.ShearLowDimension

/-!
# Form-bounded shears for every finite-entropy initial configuration
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {θ : ℝ} {c : Cell m}

theorem admissible_form (hN : 0 < N) (hp : FiniteEntropyDensity (base N m) p)
    (hs : Speed g) (hb : FormMultiplier g) : Admissible p g 1 1 := by
  let e := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  obtain ⟨ρ,w,h⟩ := free_particle hN e hp
  have hv := spectrum zero_le_one e.orthonormal (parallel_zero m) h.toProbabilityData h.equation
  apply (hv.current_iff one_pos e.orthonormal hs.measurable h.initial_law).mp
  rw [visit_current ρ 1 e.orthonormal hs.measurable]
  obtain ⟨C,hC⟩ := hb
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hf := (h.nine 1 ht).1.fisher
  have hj := h.gradient.slices h.measurable h.nonneg h.mass e.orthonormal
    ((ae_restrict_mem measurableSet_Icc).mono fun t hx => (h.nine t hx).1.fisher)
  have hw := hf.gradient ht h.measurable h.nonneg h.mass e.orthonormal hj
  have hg := hs.measurable.comp (transverse_preserving m).measurable
  intro i
  exact (visit_integrable ρ 1 i hs.measurable).mpr
    (hw.form_estimate e h.measurable h.nonneg h.mass zero_le_one (form_lift hC)
      hg (fun z x => hs.periodic (fun j => z j.succ) (transverse x)) i).1

theorem form_solution (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e) (hp : FiniteEntropyDensity (base N m) p)
    (hb : FormMultiplier g) :
    ∃ ρ w, Solution p ρ w e g κ θ σ T :=
  solution_of_admissible hN hT hθ hle e hk hd ha hF hp
    (admissible_form hN hp (speed_of_divergence e hF) hb)

/-- The critical exponent is set by the transverse dimension. In two
or fewer transverse dimensions bounded divergence already suffices. -/
theorem weak_solution {q B : ℝ} (hq : (m:ℝ)/2 ≤ q)
    (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e) (hp : FiniteEntropyDensity (base N m) p)
    (hb : WeakTail (torusVolume m) q g B) :
    ∃ ρ w, Solution p ρ w e g κ θ σ T := by
  rcases le_or_gt m 2 with hm|hm
  · exact low_solution hm hN hT hθ hle e hk hd ha hF hp
  exact form_solution hN hT hθ hle e hk hd ha hF hp
    ((hb.lower (by positivity) hq).formMultiplier hm)

end

end Shear

end JabinWang
