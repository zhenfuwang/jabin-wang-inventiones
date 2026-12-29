import JabinWang.JFA.TorusReduction

/-!
# Finite periodization of a compact kinetic test

For a fixed support bound, keep every shift that can contribute near
the closed cell. The resulting finite sum is compactly supported and
has matching germs on every pair of identified faces.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C : TorusCell V} {R τ T M : ℝ} {A : Finset V} {ψ : Point V → ℝ}
    {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}

structure Periods (C : TorusCell V) (R : ℝ) (A : Finset V) : Prop where
  lattice : ∀ a ∈ A, a ∈ C.lattice
  covers : ∀ a ∈ C.lattice, ‖a‖ ≤ C.size + R → a ∈ A

theorem periods_exist (C : TorusCell V) (R : ℝ) : ∃ A, Periods C R A := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (‖C.coord.toContinuousLinearMap‖ * (C.size + R))
  let S := (univ : Set (Fin C.dim)).pi fun _ => Icc (-(N:ℤ)) (N:ℤ)
  have hS : S.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine ⟨hS.toFinset.image C.translate,?_,?_⟩
  · intro a ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    exact C.translate_mem k
  intro a ha hb
  choose k hk using (show ∀ j, ∃ n : ℤ, C.coord a j = n from ha)
  have hu : ‖C.coord a‖ ≤ (N:ℝ) :=
    (C.coord.toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans hN.le)
  refine Finset.mem_image.mpr ⟨-k,hS.mem_toFinset.mpr ?_,?_⟩
  · intro j _
    have hh := abs_le.mp ((norm_le_pi_norm (C.coord a) j).trans hu)
    rw [hk j] at hh
    change -(N:ℤ) ≤ -k j ∧ -k j ≤ (N:ℤ)
    constructor
    · exact neg_le_neg (by exact_mod_cast hh.2)
    · exact neg_le.mp (by exact_mod_cast hh.1)
  · apply C.coord.injective
    funext j
    simp [translate,hk]

def periodize (A : Finset V) (ψ : Point V → ℝ) (w : Point V) :=
  ∑ a ∈ A, ψ (w + (0,-a,0))

theorem periodize_smooth (A : Finset V) (hd : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (periodize A ψ) :=
  ContDiff.sum (f := fun a w => ψ (w + (0,-a,0))) fun _ _ =>
    hd.comp (contDiff_id.add contDiff_const)

omit [InnerProductSpace ℝ V] in
theorem periodize_compact (A : Finset V) (hs : HasCompactSupport ψ) :
    HasCompactSupport (periodize A ψ) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    apply HasCompactSupport.of_support_subset_isCompact isCompact_empty
    simp [periodize,Function.support]
  | @insert a A ha ih =>
    have he : periodize (insert a A) ψ =
        ψ ∘ (Homeomorph.addRight ((0:ℝ),-a,0)) + periodize A ψ := by
      funext w
      simp [periodize,Finset.sum_insert ha]
    rw [he]
    exact (hs.comp_homeomorph _).add ih

variable (u : Periods C R A) (hs : ∀ w ∈ tsupport ψ, ‖w.2.1‖ ≤ R)
include u hs

theorem Periods.relevant {w : Point V} (hw : ‖w.2.1‖ < C.size)
    {a : V} (ha : a ∈ C.lattice) (hn : ψ (w + (0,-a,0)) ≠ 0) : a ∈ A := by
  have hh := hs _ (subset_tsupport ψ hn)
  change ‖w.2.1 + -a‖ ≤ R at hh
  apply u.covers _ ha
  have he := norm_sub_le w.2.1 (w.2.1 + -a)
  rw [sub_add_cancel_left,neg_neg] at he
  exact he.trans (add_le_add hw.le hh)

theorem Periods.shift {w : Point V} {a : V} (ha : a ∈ C.lattice)
    (hw : ‖w.2.1‖ < C.size) (hv : ‖(w + (0,a,0)).2.1‖ < C.size) :
    periodize A ψ (w + (0,a,0)) = periodize A ψ w := by
  have he (b : V) : w + (0,a,0) + (0,-b,0) = w + (0,-(b-a),0) := by
    rw [add_assoc]
    simp [sub_eq_add_neg]
  have he' (b : V) : w + (0,a,0) + (0,-(b+a),0) = w + (0,-b,0) := by
    rw [he,add_sub_cancel_right]
  refine Finset.sum_bij_ne_zero (fun b _ _ => b-a) ?_ ?_ ?_ ?_
  · intro b hb hn
    rw [he] at hn
    exact u.relevant hs hw (C.lattice.sub_mem (u.lattice b hb) ha) hn
  · exact fun _ _ _ _ _ _ h => sub_left_injective h
  · intro b hb hn
    have hn' : ψ (w + (0,a,0) + (0,-(b+a),0)) ≠ 0 := by rwa [he']
    exact ⟨b+a,u.relevant hs hv (C.lattice.add_mem (u.lattice b hb) ha) hn',
      hn',add_sub_cancel_right _ _⟩
  · intro b _ _
    rw [he]

theorem Periods.glued : C.faces.Glued (periodize A ψ) := by
  intro x y hxy t
  change C.identified x y at hxy
  have hc : Continuous (fun w : Point V => ‖w.2.1‖) := continuous_snd.fst.norm
  have hx := hc.continuousAt (x := (t,x))
  have hy := hc.continuousAt (x := (t,y))
  have he : y - x = (y.1-x.1,0) := Prod.ext rfl (sub_eq_zero.mpr hxy.2.2.2.symm)
  have ht : Tendsto (fun w : Point V => w + (0,y.1-x.1,0)) (𝓝 (t,x)) (𝓝 (t,y)) := by
    simpa [← he] using (continuous_id.add
      (continuous_const (y := ((0:ℝ),y.1-x.1,0)))).tendsto (t,x)
  rw [he]
  filter_upwards [hx.eventually (gt_mem_nhds (C.bounded hxy.1)),
    ht.eventually (hy.eventually (gt_mem_nhds (C.bounded hxy.2.1)))] with w hw hv
  exact u.shift hs hxy.2.2.1 hw hv


end
end JabinWang.JFA.TorusCell
