import JabinWang.PeriodicCoordinates
import JabinWang.PeriodicResolvedStability

/-!
# Averaging and entropy duality in the retained coordinates
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d} {u v : Config N m → ℝ}
  {ε : ℝ} {i : Fin N} {j : Fin d}

theorem project_averaging (c : Fin m ↪ Fin d) (hu : Averaging u) :
    Averaging (fun x => u (project c x)) :=
  ⟨project_test c hu.test,fun _ => hu.positive _,fun x => hu.even (project c x),
    (integral_preserving (project_measure c) hu.test.1.continuous.measurable).trans hu.normalized⟩

theorem Retained.close (h : Retained c φ) (hf : JointPeriodicTest φ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y, bump N m n (project c (x-y)) ≠ 0 → |φ x - φ y| ≤ ε := by
  filter_upwards [close_of_bump (fill_test c hf) hε] with n hn x y he
  simpa only [h.factor] using hn (project c x) (project c y) he

theorem Retained.div (h : ∀ a, Retained c (b a)) : Retained c (divergence b) :=
  fun x y he => Finset.sum_congr rfl fun a _ => (h a).derivative a x y he

theorem Retained.reflect (h : Retained c φ) (x : Config N d) :
    Retained c (fun y => φ (x-y)) := by
  intro y z he
  apply h
  change project c x - project c y = project c x - project c z
  rw [he]

theorem Retained.average (h : Retained c φ) (q : Config N d → ℝ) :
    Retained c (convolve φ q) := by
  intro x y he
  refine integral_congr_ae (ae_of_all _ fun z => congrArg (q z * ·) (h _ _ ?_))
  change project c x - project c z = project c y - project c z
  rw [he]

/-- A mollifier in the smaller configuration space can average the
other coordinates completely. -/
theorem resolving_retained (hb : ∀ a, JointPeriodicTest (b a))
    (h : ∀ a, Retained c (b a)) : Resolving (Retained c) b := by
  intro φ hf hφ ε hε
  obtain ⟨n,hn,hd,hf'⟩ := ((eventually_all.mpr fun a => (h a).close (hb a) hε).and
    (((Retained.div h).close (divergence_test hb) hε).and (hφ.close hf hε))).exists
  have hk := project_retained c (bump N m n)
  exact ⟨_,⟨project_averaging c (bump_averaging N m n),hn,hd⟩,
    hk.reflect,fun ψ _ => hk.average ψ,hf'⟩

theorem projected_entropy (c : Fin m ↪ Fin d) (hu : Measurable u) :
    entropyIntegral (fun x => u (project c x)) = entropyIntegral u :=
  integral_preserving (project_measure c) (g := fun y => entropy (u y))
    (((hu.mul hu.log).sub hu).add measurable_const)

theorem projected_test (c : Fin m ↪ Fin d) (hu : Measurable u) (hv : JointPeriodicTest v) :
    entropyTest (base N d) (fun x => u (project c x)) (fun _ => 1)
      (fun x => v (project c x)) = entropyTest (base N m) u (fun _ => 1) v := by
  have h := hv.1.continuous.measurable
  unfold entropyTest
  exact congrArg₂ (· - ·) (congrArg (· + 1) (integral_preserving (project_measure c)
    (g := fun x => u x * v x) (hu.mul h))) (integral_preserving (project_measure c)
      (g := fun x => 1 * Real.exp (v x)) (measurable_const.mul h.exp))

/-- Any density on the retained coordinates, extended by the uniform
law in the other coordinates, has its full entropy visible to the tests. -/
theorem determines_retained (c : Fin m ↪ Fin d) (hu : Measurable u)
    (hp : ∀ x, 0 ≤ u x) (hm : (∫ x, u x ∂base N m) = 1)
    (he : p =ᵐ[base N d] fun x => u (project c x)) : DeterminesEntropy (Retained c) p := by
  refine DeterminesEntropy.congr ?_ he.symm
  intro r hr
  rw [projected_entropy c hu]
  exact determines_all hp hm hu r fun v hv _ => (projected_test c hu hv).symm.trans_le
    (hr _ (project_test c hv) (project_retained c v))

end PeriodicFlow

end JabinWang
