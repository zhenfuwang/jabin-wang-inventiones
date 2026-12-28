import JabinWang.WeightedScoreSlice
import JabinWang.JointMollifier

/-!
# Torus averaging of the score and its moments
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

namespace ScoreSmoothing

/-- The integral here uses only the values on a fundamental cell.
In particular, a representative of the score at zeros of the
density need not itself be periodic. -/
def average (k : ℕ) (b : Cell d → ℝ) (x : Cell d) :=
  ∫ y, torusMollifier d k (y-x) * b y ∂torusVolume d

theorem kernel_nonneg (k : ℕ) (x : Cell d) : 0 ≤ torusMollifier d k x :=
  tsum_nonneg fun _ => (smallBump (Cell d) k).nonneg_normed _

theorem average_input (hi : Integrable b (torusVolume d)) (k : ℕ) (x : Cell d) :
    Integrable (fun y => torusMollifier d k (y-x) * b y) (torusVolume d) := by
  obtain ⟨B,hB⟩ := (torusMollifier_test d k).bounded
  exact hi.bdd_mul ((torusMollifier_test d k).1.continuous.measurable.comp
    (measurable_id.sub measurable_const)).aestronglyMeasurable ⟨B,fun _ => hB _⟩

theorem average_prod (hi : Integrable b (torusVolume d)) (k : ℕ) :
    Integrable (fun z : Cell d × Cell d => torusMollifier d k (z.2-z.1) * b z.2)
      ((torusVolume d).prod (torusVolume d)) := by
  obtain ⟨B,hB⟩ := (torusMollifier_test d k).bounded
  exact (hi.comp_snd _).bdd_mul ((torusMollifier_test d k).1.continuous.measurable.comp
    (measurable_snd.sub measurable_fst)).aestronglyMeasurable ⟨B,fun _ => hB _⟩

theorem average_integrable (hi : Integrable b (torusVolume d)) (k : ℕ) :
    Integrable (average k b) (torusVolume d) :=
  (average_prod hi k).integral_prod_left

theorem average_mass (hi : Integrable b (torusVolume d)) (k : ℕ) :
    (∫ x, average k b x ∂torusVolume d) = ∫ y, b y ∂torusVolume d := by
  unfold average
  rw [integral_integral_swap (average_prod hi k)]
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only
    rw [integral_mul_const,integral_cell_sub (torusMollifier_test d k).2,
      PeriodicFlow.torus_mass,one_mul])

theorem smooth_eq (hi : Integrable b (torusVolume d))
    (hp : ∀ a : Fin d → ℤ, Function.Periodic b (fun j => (a j : ℝ)))
    (k : ℕ) : smoothSeq volume b k = average k b := by
  funext x
  rw [smoothSeq_eq_torus hi hp,average]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem smooth_lipschitz (hw : TorusW11 p s) (k : ℕ) :
    CellLipschitz (smoothSeq volume p k) :=
  CellLipschitz.of_c1 ((smoothSeq_smooth hw.locally_integrable k).of_le (by simp))
    (fun a => smoothSeq_periodic (hw.periodic a) k)

theorem smooth_nonneg (hw : TorusW11 p s)
    (h0 : ∀ᵐ x ∂torusVolume d, 0 ≤ p x) (k : ℕ) (x : Cell d) :
    0 ≤ smoothSeq volume p k x := by
  rw [smooth_eq hw.integrable hw.periodic,average]
  exact integral_nonneg_of_ae (h0.mono fun _ hx => mul_nonneg (kernel_nonneg _ _) hx)

theorem smooth_mass (hw : TorusW11 p s) (k : ℕ) :
    (∫ x, smoothSeq volume p k x ∂torusVolume d) = ∫ x, p x ∂torusVolume d := by
  rw [smooth_eq hw.integrable hw.periodic,average_mass hw.integrable]

end ScoreSmoothing

end
end Inviscid
end JabinWang
