import JabinWang.DelortKernel

/-!
# Pointwise kernel representatives

A bounded periodic function can be changed on a null set to obey
its bound everywhere and vanish at the origin. The same construction
works for an odd velocity bounded by the inverse distance. In that
case we discard exceptional pairs of opposite points together.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter

variable {d : ℕ} {f : Cell d → ℝ} {A : ℝ}

theorem distance_periodic (b : Fin d → ℤ) :
    Function.Periodic (fun x : Cell d => ‖torusPoint x‖) (fun i => (b i : ℝ)) := by
  intro x
  apply congrArg norm
  funext j
  simp [torusPoint]

theorem distance_neg (x : Cell d) : ‖torusPoint (-x)‖ = ‖torusPoint x‖ := by
  have he : torusPoint (-x) = -torusPoint x := by funext j; simp [torusPoint]
  rw [he, norm_neg]

theorem distance_positive (hd : 0 < d) : ∀ᵐ x ∂torusVolume d, 0 < ‖torusPoint x‖ := by
  rw [ae_iff]
  simp only [not_lt]
  refine le_bot_iff.mp ((torusBall_volume_le d (le_refl 0)).trans ?_)
  simp [zero_pow hd.ne']

theorem periodic_ae_eq {g : Cell d → ℝ}
    (hf : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hg : ∀ b : Fin d → ℤ, Function.Periodic g (fun j => (b j : ℝ)))
    (he : f =ᵐ[torusVolume d] g) : f =ᵐ[volume] g := by
  have hv : ∀ᵐ x ∂torusVolume d, (f - g) x = 0 :=
    he.mono fun _ h => sub_eq_zero.mpr h
  exact (periodic_ae_of_cell (p := (· = 0)) (fun b => (hf b).sub (hg b)) hv).mono
    fun _ h => sub_eq_zero.mp h

structure Representative (f g : Cell d → ℝ) : Prop where
  measurable : Measurable g
  periodic : ∀ b : Fin d → ℤ, Function.Periodic g (fun j => (b j : ℝ))
  agree : f =ᵐ[volume] g
  zero : g 0 = 0

theorem bounded_representative (hd : 0 < d) (hA : 0 ≤ A) (hm : Measurable f)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (ha : ∀ᵐ x ∂torusVolume d, |f x| ≤ A) :
    ∃ g, Representative f g ∧ ∀ x, |g x| ≤ A := by
  let g := fun x => if 0 < ‖torusPoint x‖ ∧ |f x| ≤ A then f x else 0
  have hg (b : Fin d → ℤ) : Function.Periodic g (fun j => (b j : ℝ)) := by
    intro x
    have he := distance_periodic b x
    dsimp only at he
    simp only [g, hp b x, he]
  refine ⟨g, ⟨?_, hg, periodic_ae_eq hp hg ?_, ?_⟩, fun x => ?_⟩
  · exact Measurable.ite ((measurableSet_lt measurable_const continuous_torusPoint.norm.measurable).inter
      (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)) hm measurable_const
  · filter_upwards [distance_positive hd, ha] with x hx h
    exact (if_pos ⟨hx, h⟩).symm
  · have hz : torusPoint (0 : Cell d) = 0 := by funext j; simp [torusPoint]
    simp [g, hz]
  · unfold g
    split
    · exact ‹_ ∧ _›.2
    · simpa using hA

theorem odd_representative (hA : 0 ≤ A) (hm : Measurable f)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (ha : ∀ᵐ x ∂torusVolume d, |f x| * ‖torusPoint x‖ ≤ A)
    (ho : ∀ᵐ x ∂torusVolume d, f (-x) = -f x) :
    ∃ g, Representative f g ∧ (∀ x, g (-x) = -g x) ∧
      ∀ x, |g x| * ‖torusPoint x‖ ≤ A := by
  let g := fun x => if |f x| * ‖torusPoint x‖ ≤ A ∧ f (-x) = -f x then f x else 0
  have hg (b : Fin d → ℤ) : Function.Periodic g (fun j => (b j : ℝ)) := by
    intro x
    have he := distance_periodic b x
    dsimp only at he
    have hn : -(x + fun j => (b j : ℝ)) = -x - fun j => (b j : ℝ) := by abel
    simp only [g, hp b x, he, hn, (hp b).sub_eq]
  have hs (x) : g (-x) = -g x := by
    by_cases h : f (-x) = -f x
    · simp only [g, h, distance_neg, neg_neg, abs_neg, and_true]
      split <;> simp
    have hn : f x ≠ -f (-x) := by intro he; apply h; rw [he, neg_neg]
    simp [g, h, hn]
  refine ⟨g, ⟨?_, hg, periodic_ae_eq hp hg ?_, ?_⟩, hs, fun x => ?_⟩
  · exact Measurable.ite ((measurableSet_le ((continuous_abs.measurable.comp hm).mul continuous_torusPoint.norm.measurable)
      measurable_const).inter (measurableSet_eq_fun (hm.comp measurable_neg) hm.neg)) hm measurable_const
  · filter_upwards [ha, ho] with x hx h
    exact (if_pos ⟨hx, h⟩).symm
  · have he := hs 0
    rw [neg_zero] at he
    linarith
  · unfold g
    split
    · exact ‹_ ∧ _›.1
    · simpa using hA

end JabinWang.Inviscid
