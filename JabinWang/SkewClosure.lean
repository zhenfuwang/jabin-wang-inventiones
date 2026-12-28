import JabinWang.SkewHeatLimit

/-!
# A comparison principle for the combined diffusion and skew flux
-/

namespace JabinWang

open MeasureTheory Filter Set Inviscid
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

open RoughReference

variable {A : Potential d}

/-- The last argument is the time primitive of the heat operator
tested against the particle measure, including the skew action. -/
abbrev Claim (d : ℕ) :=
  (ℝ × Cell d → ℝ) → (ℝ → Fin d → Cell d → ℝ) → (ℝ → ℝ) → Prop

def pairing (A : Potential d) (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (σ : ℝ)
    (l : ℝ × Cell d → ℝ) (s : ℝ) :=
  integrated q (heatOperator σ l) s + gradientAction w e (A.flux 0 (testGradient l)) s

structure Principle (A : Potential d) (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (σ t c B C G : ℝ) (H : Claim d) : Prop where
  smooth : ∀ {r}, Profile r c G →
    RegularDensity (Function.uncurry r) (testGradient (Function.uncurry r)) c B C →
    H (Function.uncurry r) (testGradient (Function.uncurry r))
      (pairing A q w e σ (fun z => Real.log (r z.1 z.2)))
  close : ∀ {vₙ gₙ p g b} {bₙ : ℕ → ℝ → ℝ}, Approximation vₙ gₙ p g c B C t →
    (∀ n a, (∫ x, vₙ n (a,x) ∂torusVolume d) = 1) →
    (∀ n, H (vₙ n) (gₙ n) (bₙ n)) →
    (∀ᵐ s ∂volume.restrict (Icc 0 t), Tendsto (fun n => bₙ n s) atTop (𝓝 (b s))) → H p g b

variable {H : Claim d}

theorem Principle.weak (h : Principle A q w e σ t c B C G H)
    (he : Orthonormal ℝ e) (hq : ProbabilityData q t)
    (hF : FieldCurrent q F t) (hw : ∀ s ∈ Icc 0 t, GradientSlab q w e s)
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : LipschitzTest p a g C) (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1)
    (hd : DivergencePath (A.flux σ g) (fun z => a z - b z) (A.limitBound σ C) t)
    (hb : SourceBound F b R t) (hg : Envelope g G) (hG : 0 ≤ G) :
    H p g (integrated q (logHeat e σ p b g)) :=
  h.close (mollification hp hc hC hv hm t) (mass_mollified hp hm)
    (bₙ := fun n => pairing A q w e σ (logMollified p n))
    (fun n => h.smooth (hg.profile hG hp hc hv hm n) ((mollification hp hc hC hv hm t).seq n))
    (A.heat_limit he hq hF hw hp hc hC hv hm hd hb)

/-- A single principle applies to inequalities and exact balances. -/
theorem Principle.balance (h : Principle A q w e σ t c B C G H)
    (he : Orthonormal ℝ e) (hq : ProbabilityData q t)
    (hF : FieldCurrent q F t) (hw : ∀ s ∈ Icc 0 t, GradientSlab q w e s)
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1)
    (ht : t < T) (hbal : A.Balance p b g σ T)
    (hb : SourceControl F b R) (hg : Envelope g G) (hG : 0 ≤ G) :
    H p g (integrated q (logHeat e σ p b g)) := by
  obtain ⟨ha,ht'⟩ := averageScale_spec ht
  have hh (n) := (ha n).1.1
  let v n := timeAverage (averageScale t T n) p
  let a n := averageGradient (averageScale t T n) g
  let u n := logHeat e σ (v n) (timeAverage (averageScale t T n) b) (a n)
  have hsrc (n) := (hb.average (hh n) t).log he (hp.averaged_test (hh n)) hc
    (hp.average (hh n)).lower σ
  have hl := source_limit (U := u) (b := logHeat e σ p b g) hsrc
    (hp.heat_limit hc hb hh ht' e σ t) hq hF
  have hmass (n) := mass_average hp.continuous hm (hh n)
  exact h.close (average_approximation hp hc hC hh ht' t) hmass (bₙ := fun n => integrated q (u n))
    (fun n => h.weak he hq hF hw (hp.average (hh n)) hc hC (hp.averaged_test (hh n))
      (hmass n) (A.average hbal hp hb (hh n) (ha n).2) (hb.average (hh n) t)
      (hg.average (hh n)) hG)
    (hl.mono fun _ hs => hs.tendsto)

end Skew

end

end JabinWang
