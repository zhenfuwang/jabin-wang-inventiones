import JabinWang.ExistenceTimeWeight
import JabinWang.ConfigurationTime
import JabinWang.JointSections

/-!
# Space and time derivatives of smooth periodic tests
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

abbrev Config (N d : ℕ) := Fin N → Cell d
abbrev SpaceTime (N d : ℕ) := ℝ × Config N d
abbrev Axis (N d : ℕ) := Fin N × Fin d

noncomputable abbrev base (N d : ℕ) := Measure.pi fun _ : Fin N => torusVolume d
noncomputable abbrev region (N d : ℕ) (T : ℝ) := slab (base N d) T
abbrev Population (N d : ℕ) (T : ℝ) := State (region N d T) (Axis N d)

noncomputable def dt (φ : SpaceTime N d → ℝ) (z : SpaceTime N d) :=
  deriv (fun s => φ (s,z.2)) z.1

noncomputable def dx (i : Fin N) (j : Fin d) (φ : SpaceTime N d → ℝ) (z : SpaceTime N d) :=
  jointPartial i j (fun x => φ (z.1,x)) z.2

variable {φ : SpaceTime N d → ℝ}

theorem dx_moving (h : MovingConfiguration φ) (i : Fin N) (j : Fin d) :
    MovingConfiguration (dx i j φ) :=
  ⟨smooth_moving_partial h.smooth i j, fun s => (partial_joint (h.slice s) i j).2.1⟩

theorem space_ae (N d : ℕ) : ∀ᵐ x ∂base N d, x ∈ Icc (0 : Config N d) 1 := by
  have hc : ∀ᵐ y ∂torusVolume d, y ∈ Icc (0 : Cell d) 1 := by
    unfold torusVolume
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      with y hy
    exact ⟨fun j => (hy j (mem_univ _)).1, fun j => (hy j (mem_univ _)).2.le⟩
  have ha : ∀ᵐ x ∂base N d, ∀ i, x i ∈ Icc (0 : Cell d) 1 := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae hc
  exact ha.mono fun _ hx => ⟨fun i => (hx i).1, fun i => (hx i).2⟩

theorem region_top (hm : Measurable φ)
    (hc : ContinuousOn φ (Icc 0 T ×ˢ (Icc (0 : Config N d) 1))) :
    MemLp φ ∞ (region N d T) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine memLp_top_of_bound hm.aestronglyMeasurable C ?_
  filter_upwards [slab_time (base N d) T, Measure.quasiMeasurePreserving_snd.ae (space_ae N d)]
    with z ht hx using hC _ ⟨ht,hx⟩

theorem moving_top (T : ℝ) (h : MovingConfiguration φ) : MemLp φ ∞ (region N d T) :=
  region_top h.smooth.continuous.measurable h.smooth.continuous.continuousOn

theorem dt_top (T : ℝ) (h : MovingConfiguration φ) : MemLp (dt φ) ∞ (region N d T) :=
  region_top h.time.measurable h.time.continuousOn

/-- The test need only vanish at the terminal time. -/
structure Test (N d : ℕ) (T : ℝ) where
  val : SpaceTime N d → ℝ
  moving : MovingConfiguration val
  terminal : ∀ x, val (T,x) = 0

end JabinWang.Existence
