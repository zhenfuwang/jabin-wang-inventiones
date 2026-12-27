import JabinWang.ExistenceFeasible
import JabinWang.ExistenceSign
import JabinWang.ExistenceTail

/-!
# The entropy inequality at almost every time
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {J Y : Type*} [Fintype J] {T S : ℝ}
  {D : State (slab μ T) J → Prop} {P : Production (slab μ T) J}
  {R : Y → State (slab μ T) J → ℝ}

noncomputable def slice (μ : Measure Ω) (g : ℝ × Ω → ℝ) (s : ℝ) := ∫ x, g (s,x) ∂μ

theorem integral_time_mul {g : ℝ × Ω → ℝ} (hg : Integrable g (slab μ T))
    {a : ℝ → ℝ} (ha : Continuous a) :
    (∫ z, g z * a z.1 ∂slab μ T) = ∫ s in Ioc 0 T, slice μ g s * a s := by
  have hi : Integrable (fun z => g z * a z.1) (slab μ T) :=
    hg.mul_of_top_left (time_top μ T ha)
  rw [integral_prod _ hi]
  simp only [slice, integral_mul_const]

theorem Production.recover (P : Production (slab μ T) J) (hT : 0 ≤ T)
    {v : State (slab μ T) J} (hv : v.FiniteCost)
    (h : ∀ w : TimeWeight T, P.penalty S w v ≤ 0) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), slice μ v.H t +
      (∫ s in Ioc 0 t, slice μ (P.value v) s) ≤ S := by
  have hg : IntegrableOn (slice μ v.H) (Ioc 0 T) := hv.entropy.integral_prod_left
  have hk : IntegrableOn (slice μ (P.value v)) (Ioc 0 T) :=
    (P.integrable hv).integral_prod_left
  let g t := slice μ v.H t + (∫ s in Ioc 0 t, slice μ (P.value v) s) - S
  have hi : IntegrableOn g (Ioc 0 T) :=
    ((Integrable.add hg (primitive_integrable hk))).sub (integrable_const _)
  suffices ∀ᵐ t ∂volume.restrict (Ioc 0 T), g t ≤ 0 from
    this.mono fun t ht => sub_nonpos.mp ht
  apply ae_nonpos_of_continuous hi
  intro a ha hn
  apply remove_shift (B := (∫ s in Ioc 0 T, slice μ (P.value v) s) - S)
  intro b hb
  let w : TimeWeight T := ⟨a,b,ha,fun t _ => hn t,hb⟩
  have hh := h w
  rw [P.penalty_eq _ _ hv, integral_time_mul hv.entropy w.continuous,
    integral_time_mul (P.integrable hv) w.tail_continuous, w.expand hT hg hk S] at hh
  exact hh

theorem Balance.exists_solution (h : Balance S P D R) :
    ∃ q : State (slab μ T) J, q.FiniteCost ∧ D q ∧ (∀ y, R y q = 0) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), slice μ q.H t +
        (∫ s in Ioc 0 t, slice μ (P.value q) s) ≤ S := by
  obtain ⟨q,hq,hd,hr,hh⟩ := h.solve
  exact ⟨q,hq,hd,hr,P.recover h.time hq hh⟩

end JabinWang.Existence
