import JabinWang.JFA.FlowStart

/-!
# A particle flow for a constant interaction kernel

Each particle feels (N - 1) / N times the force. The phase map is
free streaming followed by a common translation in both coordinates.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

open Split

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def acceleration (a : V) (n : ℕ) : V := (n:ℝ)⁻¹ • ((n - 1) • a)

theorem drift_constant (a : V) {n : ℕ} (t : ℝ) (z : Fin n → Phase V) (i : Fin n) :
    particleDrift Prod.fst (convolutionForce (fun _ => a)) n t z i = acceleration a n := by
  simp [particleDrift,convolutionForce,acceleration,Finset.card_erase_of_mem]

private def translate {Y : Type*} [AddCommGroup Y] [MeasurableSpace Y]
    [MeasurableSub₂ Y] (m : Measure Y)
    (u : Y) (h : MeasurePreserving (fun y => y + u) m m) : Shuffle m where
  fwd y := y + u
  back y := y - u
  mp := h
  rev := measurable_id.sub measurable_const
  cancel := ae_of_all _ fun _ => add_sub_cancel_right _ _

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (dx dv : Measure V) [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
    (a : V) (n : ℕ)

def constantFlow : VolumeFlow (iid (dx.prod dv) n) where
  step t := (streamN (flat dx) dv t n).thenMap
    (translate (iid (dx.prod dv) n) (fun _ =>
      ((t^2/2) • acceleration a n, t • acceleration a n)) (by
        refine measurePreserving_pi (fun _ => dx.prod dv) (fun _ => dx.prod dv)
          (f := fun _ z => z + ((t^2/2) • acceleration a n, t • acceleration a n)) ?_
        exact fun _ => (measurePreserving_add_right dx _).prod (measurePreserving_add_right dv _)))
  forward := by
    refine measurable_pi_lambda _ fun i => ?_
    change Measurable (fun w : ℝ × (Fin n → Phase V) =>
      ((w.2 i).1 + w.1 • (w.2 i).2 + (w.1^2/2) • acceleration a n,
        (w.2 i).2 + w.1 • acceleration a n))
    fun_prop
  backward := by
    refine measurable_pi_lambda _ fun i => ?_
    change Measurable (fun w : ℝ × (Fin n → Phase V) =>
      ((w.2 i).1 - (w.1^2/2) • acceleration a n - w.1 • ((w.2 i).2 - w.1 • acceleration a n),
        (w.2 i).2 - w.1 • acceleration a n))
    fun_prop
  start := by
    funext z i
    simp [Shuffle.thenMap,streamN,stream,flat,translate]

theorem constantFlow_apply (t : ℝ) (z : Fin n → Phase V) (i : Fin n) :
    ((constantFlow dx dv a n).step t).fwd z i =
      ((z i).1 + t • (z i).2 + (t^2/2) • acceleration a n,
        (z i).2 + t • acceleration a n) := rfl

theorem constantFlow_solves (T : ℝ) :
    (constantFlow dx dv a n).solves (convolutionForce (fun _ => a)) T := by
  refine ae_of_all _ fun z => ?_
  let v := fun i : Fin n => fun t : ℝ => ((z i).2 + t • acceleration a n, acceleration a n)
  have hd (i : Fin n) (t : ℝ) :
      HasDerivAt (fun s => ((constantFlow dx dv a n).step s).fwd z i) (v i t) t := by
    have hp : HasDerivAt (fun s : ℝ => s^2/2) t t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
      simp
    have hx := ((hasDerivAt_id' t).smul_const (z i).2).const_add (z i).1
    have hv := ((hasDerivAt_id' t).smul_const (acceleration a n)).const_add (z i).2
    simpa only [constantFlow_apply,v,one_smul] using
      (hx.add (hp.smul_const (acceleration a n))).prodMk hv
  constructor
  · intro i
    have hc : Continuous (v i) := by unfold v; fun_prop
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C.toNNReal,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := v i) (fun t _ => (hd i t).hasDerivWithinAt) ?_⟩
    exact fun t ht => NNReal.coe_le_coe.mp ((hC t ht).trans (Real.le_coe_toNNReal C))
  · intro i
    refine ae_of_all _ fun t => ?_
    rw [drift_constant]
    exact hd i t

end
end JabinWang.JFA.Examples
