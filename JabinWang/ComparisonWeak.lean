import JabinWang.ComparisonHeat

/-!
# Particle comparison for a distributional heat balance
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M ξ η : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

abbrev Assertion (d : ℕ) :=
  (ℝ × Cell d → ℝ) → (ℝ → Fin d → Cell d → ℝ) → (ℝ × Cell d → ℝ) → Prop

/-- The identity and the one-sided bound both pass through the same
two approximations. Only the integrated heat pairing is tested weakly. -/
structure Rule (q : ℝ → (Fin N → Cell d) → ℝ) (σ t c B C G : ℝ) (H : Assertion d) : Prop where
  profile : ∀ {r}, Profile r c G →
    RegularDensity (Function.uncurry r) (testGradient (Function.uncurry r)) c B C → H (Function.uncurry r) (testGradient (Function.uncurry r))
    (heatOperator σ (fun z => Real.log (r z.1 z.2)))
  close : ∀ {vₙ gₙ p g b} {bₙ : ℕ → ℝ × Cell d → ℝ}, Approximation vₙ gₙ p g c B C t →
    (∀ n a, (∫ x, vₙ n (a,x) ∂torusVolume d) = 1) →
    (∀ n, H (vₙ n) (gₙ n) (bₙ n)) →
    (∀ᵐ s ∂volume.restrict (Icc 0 t), Tendsto (fun n => integrated q (bₙ n) s)
      atTop (𝓝 (integrated q b s))) → H p g b

variable {H : Assertion d}

theorem Path.weak (h : Path q w e F f κ W U τ t)
    (hH : Rule q σ t c B C G H)
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : LipschitzTest p a g C) (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1)
    (hw : WeakHeat σ g a b C t) (hb : SourceBound F b R₀ t)
    (hg : Envelope g G) (hG : 0 ≤ G) :
    H p g (logHeat e σ p b g) :=
  hH.close (mollification hp hc hC hv hm t) (mass_mollified hp hm)
    (bₙ := fun n => heatOperator σ (logMollified p n))
    (fun n => hH.profile (hg.profile hG hp hc hv hm n) ((mollification hp hc hC hv hm t).seq n))
    (h.heat_limit hp hc hC hv hm hw hb)

/-- Time averaging only needs a right-hand margin in the time interval.
There is no assumption on the time derivative of the original density. -/
theorem Path.balance (h : Path q w e F f κ W U τ t)
    (hH : Rule q σ t c B C G H)
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1)
    {T : ℝ} (hT : t < T) (hbal : HeatBalance p b g σ T)
    (hb : SourceControl F b R₀) (hg : Envelope g G) (hG : 0 ≤ G) :
    H p g (logHeat e σ p b g) := by
  obtain ⟨ha, ht⟩ := averageScale_spec hT
  have hh (n) := (ha n).1.1
  let v n := timeAverage (averageScale t T n) p
  let a n := averageGradient (averageScale t T n) g
  let u n := logHeat e σ (v n) (timeAverage (averageScale t T n) b) (a n)
  have hsrc (n) := (hb.average (hh n) t).log h.basis (hp.averaged_test (hh n)) hc
    (hp.average (hh n)).lower σ
  have hl := source_limit (U := u) (b := logHeat e σ p b g) hsrc
    (hp.heat_limit hc hb hh ht e σ t) h.probability h.current
  have hmass (n) := mass_average hp.continuous hm (hh n)
  exact hH.close (average_approximation hp hc hC hh ht t) hmass (bₙ := u)
    (fun n => h.weak hH (hp.average (hh n)) hc hC (hp.averaged_test (hh n))
      (hmass n) (hbal.average hp hb (hh n) (ha n).2) (hb.average (hh n) t)
      (hg.average (hh n)) hG)
    (hl.mono fun _ hs => hs.tendsto)

theorem Path.bound_rule (h : Path q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hθ : 0 < θ) (hξ : Damping σ τ ξ η) (c B C G : ℝ) :
    Rule q σ t c B C G (Bound q w e F f κ σ τ ξ η θ c G t) :=
  ⟨fun hv _ => h.profile hk hd hv hξ hθ, fun ha hm hu hb => ha.close h hk hd hm hu hb⟩

end RoughReference

end JabinWang
