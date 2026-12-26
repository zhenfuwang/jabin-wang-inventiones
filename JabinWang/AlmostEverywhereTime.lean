import JabinWang.IntegralGronwall
import Mathlib.Topology.Semicontinuous
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Almost-everywhere entropy bounds in time

Definition 2 requires entropy dissipation only at almost every time.
The time comparison uses the continuous primitive of the shifted entropy.
Lower semicontinuity of a chosen representative then yields a bound at
every endpoint of a nondegenerate interval.
-/

namespace JabinWang
open MeasureTheory Set Filter Topology

/-- A comparison valid almost everywhere controls the continuous majorant
at every endpoint, even where the original comparison might fail. -/
theorem integral_gronwall_majorant_ae {u : ℝ → ℝ} {t A K : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hi : IntervalIntegrable u volume 0 t)
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 t), u s ≤ A + K * ∫ v in (0 : ℝ)..s, u v) :
    A + K * (∫ v in (0 : ℝ)..t, u v) ≤ Real.exp (K * t) * A := by
  let F (s : ℝ) := A + K * ∫ v in (0 : ℝ)..s, u v
  have hcont := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht] at hcont
  have hF : ContinuousOn F (Icc 0 t) := continuousOn_const.add (continuousOn_const.mul hcont)
  have hFi : IntervalIntegrable F volume 0 t := hF.intervalIntegrable_of_Icc ht
  have hh : u ≤ᵐ[volume.restrict (Icc 0 t)] F := h
  change F t ≤ Real.exp (K * t) * A
  refine integral_gronwall (u := F) (A := A) ht hK hFi ?_
  intro s hs
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hs' : uIcc 0 s ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs.1, uIcc_of_le ht]
    exact hsub
  have hle : u ≤ᵐ[volume.restrict (Icc 0 s)] F :=
    ae_mono (Measure.restrict_mono hsub (le_refl volume)) hh
  have hInt := intervalIntegral.integral_mono_ae_restrict hs.1
    (hi.mono_set hs') (hFi.mono_set hs') hle
  exact add_le_add_left (mul_le_mul_of_nonneg_left hInt hK) A

/-- The shifted form of (42) with the almost-everywhere quantifier of (8).
The affine error is frozen separately at each comparison time. -/
theorem entropy_gronwall_ae {H : ℝ → ℝ} {N : ℕ} {t a b K : ℝ}
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hK : 0 ≤ K) (hi : IntervalIntegrable H volume 0 t)
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 t), H s ≤ H 0 + (a + b * s) +
      K * ∫ v in (0 : ℝ)..s, (H v + 1 / (N : ℝ))) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      H s + 1 / (N : ℝ) ≤ Real.exp (K * s) * (H 0 + 1 / N + (a + b * s)) := by
  have hu : IntervalIntegrable (fun v => H v + 1 / (N : ℝ)) volume 0 t :=
    hi.add intervalIntegrable_const
  filter_upwards [h, ae_restrict_mem measurableSet_Icc] with s hcomp hs
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hs' : uIcc 0 s ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs.1, uIcc_of_le ht]
    exact hsub
  refine le_trans ?_ (integral_gronwall_majorant_ae hs.1 hK (hu.mono_set hs') ?_)
  · linarith only [hcomp]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h,
      ae_restrict_mem measurableSet_Icc] with q hq hqs
    linarith only [hq, mul_le_mul_of_nonneg_left hqs.2 hb]

/-- A lower semicontinuous representative inherits a continuous upper
bound at every time. Positive interval length is essential at the endpoints. -/
theorem le_of_ae_le_Icc {H B : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hH : LowerSemicontinuousOn H (Icc 0 t)) (hB : ContinuousOn B (Icc 0 t))
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 t), H s ≤ B s) : ∀ s ∈ Icc 0 t, H s ≤ B s := by
  intro s hs
  by_contra! hlt
  obtain ⟨c, hcB, hcH⟩ := exists_between hlt
  have hlow : ∀ᶠ q in 𝓝[Icc 0 t] s, B q < c := (hB s hs).eventually (gt_mem_nhds hcB)
  have hbad : ∀ᶠ q in 𝓝[Icc 0 t] s, B q < H q :=
    (hlow.and (hH s hs c hcH)).mono fun _ hq => hq.1.trans hq.2
  obtain ⟨U, hU, ho, hsU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hbad)
  have hs' : s ∈ closure (Ioo 0 t) := (closure_Ioo ht.ne).symm ▸ hs
  have hinter := mem_closure_iff.mp hs' U ho hsU
  obtain ⟨q, hq, hqU, hqt⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict h)).exists_mem_open
    (ho.inter isOpen_Ioo) hinter
  have hq' : q ∈ Icc 0 t := Ioo_subset_Icc_self hqt
  exact (not_lt.mpr (hq hq')) (hU hqU hq')

end JabinWang
