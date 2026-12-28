import JabinWang.PeriodicResolution

/-!
# Time-integrated entropy production and directional Fisher bounds
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {C D : ℝ → Axis N d → ℝ} {μ : ℝ → Config N d → ℝ}
  {B ε : ℝ}

/-- The directional bounds are recorded only almost everywhere in time.
No derivative of the unsmoothed law occurs in the definition. -/
structure Budget (ρ : ℝ → Config N d → ℝ) (C : ℝ → Axis N d → ℝ) (T : ℝ) : Prop where
  nonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ ρ t x
  mass : ∀ t ∈ Icc 0 T, (∫ x, ρ t x ∂base N d) = 1
  localTrace : LocalTrace ρ T
  measurable : ∀ t ∈ Icc 0 T, Measurable (ρ t)
  finite : Integrable (fun x => ρ T x * Real.log (ρ T x)) (base N d)
  bound : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ a, FisherBound (ρ t) a (C t a)
  cost : IntervalIntegrable (fun t => ∑ a, C t a) volume 0 T

noncomputable def work (p : Config N d → ℝ) (b : Axis N d → Config N d → ℝ) :=
  ∫ x, p x * divergence b x ∂base N d

/-- Terminal entropy plus dissipated Fisher information and divergence work.
The balance law compares this quantity with the initial entropy. -/
noncomputable def production (ρ : ℝ → Config N d → ℝ) (b : Axis N d → Config N d → ℝ)
    (σ T : ℝ) (C : ℝ → Axis N d → ℝ) :=
  entropyIntegral (ρ T) + σ * (∫ t in (0:ℝ)..T, ∑ a, C t a) +
    ∫ t in (0:ℝ)..T, work (ρ t) b

noncomputable def loss (B : ℝ) (C : ℝ → Axis N d → ℝ) (s : ℝ) :=
  1 + (1+B) * ((∑ a, C s a) + Fintype.card (Axis N d))

def Tested (ρ : ℝ → Config N d → ℝ) (b : Axis N d → Config N d → ℝ)
    (σ T : ℝ) (k : Config N d → ℝ) : Prop :=
  ∀ x, BalanceOn ρ b σ T (fun y => k (x-y))

namespace Budget

variable (h : Budget ρ C T)
include h

theorem integrable (ht : t ∈ Icc 0 T) : Integrable (ρ t) (base N d) :=
  integrable_of_integral_eq_one (h.mass t ht)

theorem terminal (ht : 0 ≤ T) : FiniteEntropyDensity (base N d) (ρ T) :=
  ⟨ae_of_all _ (h.nonneg T (right_mem_Icc.mpr ht)),h.mass T (right_mem_Icc.mpr ht),h.finite⟩

theorem entropy_integrable (ht : 0 ≤ T) : Integrable (fun x => entropy (ρ T x)) (base N d) :=
  (h.finite.sub (h.terminal ht).integrable).add (integrable_const 1)

theorem work_integrable (ht : 0 ≤ T) (hb : ∀ a, JointPeriodicTest (b a)) :
    IntervalIntegrable (fun s => work (ρ s) b) volume 0 T :=
  h.localTrace.integrable h.nonneg h.mass (right_mem_Icc.mpr ht) (divergence_test hb)

/-- When the equation is known on every test, the half-open trace
automatically gives a continuous representative on the closed interval. -/
theorem equation (hb : ∀ a, JointPeriodicTest (b a))
    (he : ∀ φ, JointPeriodicTest φ → BalanceOn ρ b σ T φ) : Equation ρ b σ T := by
  refine ⟨hb,h.measurable,h.nonneg,h.mass,?_,he⟩
  intro φ hf s hs
  have ht := hs.1.trans hs.2
  exact (he φ hf).continuous ht (h.localTrace.integrable h.nonneg h.mass (right_mem_Icc.mpr ht)
    (generator_test hb σ hf)) s hs

theorem loss_integrable (B : ℝ) : IntervalIntegrable (loss B C) volume 0 T :=
  IntervalIntegrable.add intervalIntegrable_const ((h.cost.add intervalIntegrable_const).const_mul _)

/-- Integrated estimate before letting the spatial resolution tend to zero.
The only time-dependent tests used are obtained by regularizing a law
whose linear balances are known at translates of one kernel. -/
theorem regularized_change (ht : 0 ≤ T) (hb : ∀ a, JointPeriodicTest (b a))
    (hB : ∀ a x, |b a x| ≤ B) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hk : Resolution k b ε) (he : Tested ρ b σ T k) :
    entropyIntegral (fun x => convolve k (ρ 0) x + ε^2) + entropyIntegral (ρ T) ≤
      production ρ b σ T C + ε * (∫ s in (0:ℝ)..T, loss B C s) +
        entropyIntegral (fun x => convolve k (ρ T) x + ε^2) := by
  have hh := path_of_local hb h.nonneg h.mass h.localTrace hk.test he
  have hp s hs := convolve_nonneg hk.positive (h.nonneg s hs)
  obtain ⟨hi,hv⟩ := hh.entropy_balance hp (pow_pos hε 2) ht
  have hw := h.work_integrable ht hb
  have hl := h.loss_integrable B
  have hm := intervalIntegral.integral_mono_ae_restrict ht
    ((hw.neg.sub (h.cost.const_mul σ)).sub (hl.const_mul ε)) hi (by
      filter_upwards [h.bound,ae_restrict_mem measurableSet_Icc] with s hs hs'
      exact hk.lower hb hB hε hσ (h.nonneg s hs') (h.mass s hs') hs)
  rw [hv,intervalIntegral.integral_sub (hw.neg.sub (h.cost.const_mul σ)) (hl.const_mul ε),
    intervalIntegral.integral_sub hw.neg (h.cost.const_mul σ)] at hm
  simp only [Pi.neg_apply,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hm
  unfold smoothed at hm
  unfold production
  linarith only [hm]

theorem regularized (ht : 0 ≤ T) (hb : ∀ a, JointPeriodicTest (b a))
    (hB : ∀ a x, |b a x| ≤ B) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hk : Resolution k b ε) (he : Tested ρ b σ T k) :
    entropyIntegral (fun x => convolve k (ρ 0) x + ε^2) ≤
      production ρ b σ T C + ε * (∫ s in (0:ℝ)..T, loss B C s) + (ε^2)^2 := by
  have hu := hk.toAveraging.entropy_upper (h.nonneg T (right_mem_Icc.mpr ht))
    (h.mass T (right_mem_Icc.mpr ht)) (h.entropy_integrable ht) (pow_pos hε 2)
  linarith only [hu,h.regularized_change ht hb hB hε hσ hk he]

end Budget

end PeriodicFlow

end JabinWang
