import JabinWang.InteriorJoint
import JabinWang.TraceEstimate

/-!
# A single continuous particle law before the terminal time

Choose the reference on the closed interval and the joint law on every
strictly shorter interval. The same estimate holds for every limit of the
original laws along a filter of good times.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {p : (Fin N → Cell d) → ℝ} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {B : ℝ → ℝ} {t s c σ σN : ℝ}

/-- A probability density and a finite relative entropy estimate
at almost every time, with a fixed continuous reference. -/
def AEEntropyBound (ρ : ℝ → (Fin N → Cell d) → ℝ) (v : ℝ → Cell d → ℝ)
    (t : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ᵐ u ∂volume.restrict (Icc 0 t), (∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ ρ u x) ∧
    (∫ x, ρ u x ∂Measure.pi fun _ => torusVolume d) = 1 ∧ EntropyAt (ρ u) (v u) (B u)

theorem AEEntropyBound.limit (h : AEEntropyBound ρ v t B) (hv : TraceReference v t c)
    (hN : 0 < N) (hB : Continuous B) (hs : s ∈ Icc 0 t)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ traceFilter t s)
    (hm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hmass : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hlim : JointConvergence ρ p l) :
    EntropyAt p (v s) (B s) :=
  hv.limit hN hs (hl.trans (traceFilter_le _ _)) hm hp hmass hlim
    (hB.continuousAt.tendsto.mono_left (hl.trans inf_le_left))
    (h.filter_mono (hl.trans inf_le_right))

/-- A fixed joint law on the half-open observation interval. -/
structure InteriorJoint (ρ q : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ) : Prop where
  localLimit : ∀ u ∈ Ioo 0 t, JointLimit ρ q u
  initial : q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0
  agree : ∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s

/-- Glue the representatives on shorter intervals without specifying
the numerical entropy estimate used to obtain them. -/
theorem InteriorJoint.of_local (ht : 0 < t)
    (hex : ∀ u ∈ Ioo 0 t, ∃ p, JointLimit ρ p u ∧
      p 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 u), p s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) :
    ∃ q, InteriorJoint ρ q t := by
  obtain ⟨q, hq⟩ := exists_interior_jointLimit (ρ := ρ) ht (fun u hu => by
    obtain ⟨p, hp, _⟩ := hex u hu
    exact ⟨p, hp⟩)
  refine ⟨q, hq, ?_, ae_Icc_of_interior ?_⟩
  · obtain ⟨u, hu⟩ := nonempty_Ioo.mpr ht
    obtain ⟨p, hp, hinit, _⟩ := hex u hu
    exact ((hq u hu).unique hp hu.1 _ (left_mem_Icc.mpr hu.1.le)).trans hinit
  · intro u hu
    obtain ⟨p, hp, _, ha⟩ := hex u hu
    filter_upwards [ha, ae_restrict_mem measurableSet_Icc] with s hs hsu
    exact ((hq u hu).unique hp hu.1 _ hsu).trans hs

theorem FirstOrder.interiorJoint (ht : 0 < t)
    (h : ∀ u ∈ Ioo 0 t, Estimate ρ r κ f u σ σN c) : ∃ q, InteriorJoint ρ q t := by
  have hex (u) (hu : u ∈ Ioo 0 t) :
      ∃ p, JointLimit ρ p u ∧ p 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
        ∀ᵐ s ∂volume.restrict (Icc 0 u), p s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s := by
    obtain ⟨_, _, p, _, hp, _, hinit, ha, _⟩ := h u hu
    exact ⟨p, hp, hinit, ha.mono fun _ hs => hs.2⟩
  exact InteriorJoint.of_local ht hex

theorem InteriorJoint.estimate (hq : InteriorJoint ρ q t) (h : AEEntropyBound ρ v t B)
    (hv : TraceReference v t c) (hN : 0 < N) (hB : Continuous B)
    (hs : s ∈ Ico 0 t) : EntropyAt (q s) (v s) (B s) := by
  obtain ⟨u, hsu, hut⟩ := exists_between hs.2
  have hu := hs.1.trans_lt hsu
  have hj := hq.localLimit u ⟨hu, hut⟩
  have hs' : s ∈ Icc 0 u := ⟨hs.1, hsu.le⟩
  haveI := traceFilter_neBot hu hs'
  have hl : traceFilter u s ≤ traceFilter t s :=
    inf_le_inf_left _ (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hut.le) le_rfl))
  exact h.limit hv hN hB (Ico_subset_Icc_self hs) hl hj.measurable.of_uncurry_left
    (hj.nonneg s) (hj.mass s hs') (fun φ hφ => hj.limit s hs' φ hφ.1.continuous.measurable hφ.2.2)

theorem InteriorJoint.lsc (hq : InteriorJoint ρ q t) (hv : TraceReference v t c)
    (hN : 0 < N) (hb : ∀ s ∈ Ico 0 t, EntropyAt (q s) (v s) (B s)) :
    LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (v s)) (Ico 0 t) := by
  intro s hs b hlt
  obtain ⟨u, hsu, hut⟩ := exists_between hs.2
  have hu := hs.1.trans_lt hsu
  have hj := hq.localLimit u ⟨hu, hut⟩
  have hgt : ∃ φ, JointPeriodicTest φ ∧ b * N <
      entropyTest (Measure.pi fun _ => torusVolume d) (q s) (productDensity N (v s)) φ := by
    by_contra! hle
    exact hlt.not_ge (hv.of_tests hN (Ico_subset_Icc_self hs) hj.measurable.of_uncurry_left
      (hj.nonneg s) (hj.mass s ⟨hs.1, hsu.le⟩) hle).bound
  obtain ⟨φ, hφ, hgt⟩ := hgt
  have hc : ContinuousOn (fun y => entropyTest (Measure.pi fun _ => torusVolume d)
      (q y) (productDensity N (v y)) φ) (Ico 0 t) :=
    ((jointLimit_interior_continuous hq.localLimit hφ.1.continuous.measurable hφ.2.2).add
      continuousOn_const).sub
      ((hv.exp_continuous (hu.le.trans hut.le) hφ).mono Ico_subset_Icc_self)
  filter_upwards [(hc s hs).eventually (lt_mem_nhds hgt), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsu)] with y hy hyt hyu
  have he : EntropyAt (q y) (v y) (particleEntropy (torusVolume d) (q y) (v y)) :=
    ⟨(hb y hyt).integrable, le_rfl⟩
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hN)).mpr (by
    have hh := hy.trans_le (he.test hN hv (Ico_subset_Icc_self hyt) (ae_of_all _ (hj.nonneg y))
      (hj.mass y ⟨hyt.1, le_of_lt hyu⟩) hφ)
    simpa only [particleEntropy, normalizedRelativeEntropy, div_mul_cancel₀ _
      (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)] using hh)

end JabinWang
