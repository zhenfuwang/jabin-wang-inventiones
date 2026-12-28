import JabinWang.ShearFormLift
import JabinWang.InfinitesimalDomination
import JabinWang.ShearWeakPower

/-!
# Exact form estimates after adjoining a longitudinal coordinate
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

variable {m : ℕ} {a b r s t δ C : ℝ} {g u : Cell m → ℝ}

theorem transverse_cost (hu : PeriodicTest u) : cost (u ∘ transverse) = cost u := by
  have hd (j : Fin (m+1)) (x : Cell (m+1)) :
      cellPartial j (u ∘ transverse) x =
        fderiv ℝ u (transverse x) (transverse (Pi.single j 1)) :=
    DFunLike.congr_fun (((hu.1.differentiable (by simp) _).hasFDerivAt.comp x
      (projection m).hasFDerivAt).fderiv) _
  have hz : transverse (Pi.single 0 1 : Cell (m+1)) = 0 := by
    ext j
    simp [transverse]
  have hs (j : Fin m) : transverse (Pi.single j.succ 1 : Cell (m+1)) = Pi.single j 1 := by
    ext k
    simp [transverse,Pi.single_apply]
  rw [cost_eq (transverse_test hu),cost_eq hu,Fin.sum_univ_succ]
  simp only [hd,hz,map_zero,zero_pow (by decide : 2 ≠ 0),integral_zero,zero_add,hs]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · exact integral_preserving (transverse_preserving m)
      (EnergyTest.square_test hu).1.continuous.measurable
  exact integral_preserving (transverse_preserving m)
    (EnergyTest.square_test (hu.partial j)).1.continuous.measurable

theorem bound_transverse (hg : Measurable g) :
    FormBound (g ∘ transverse) C ↔ FormBound g C := by
  refine ⟨fun h => ?_,form_lift⟩
  have hm := transverse_preserving m
  refine ⟨h.nonneg,(hm.integrable_comp hg.aestronglyMeasurable).mp h.integrable,fun φ hφ => ?_⟩
  have ht := h.test _ (transverse_test hφ)
  rw [transverse_cost hφ] at ht
  rw [← integral_preserving hm (hg.abs.mul (EnergyTest.square_test hφ).1.continuous.measurable)]
  exact ht

theorem form_transverse (hg : Measurable g) :
    FormMultiplier (g ∘ transverse) ↔ FormMultiplier g :=
  exists_congr fun _ => bound_transverse hg

theorem approximable_lift (h : FormApproximable g) : FormApproximable (g ∘ transverse) := by
  intro ε hε
  obtain ⟨v,hv,hp,⟨M,hM⟩,hb⟩ := h ε hε
  exact ⟨v ∘ transverse,hv.comp (transverse_preserving m).measurable,
    fun b x => hp (fun j => b j.succ) (transverse x),⟨M,fun x => hM (transverse x)⟩,
    form_lift hb⟩

open Existence

theorem approximable_transverse (hg : Measurable g)
    (hp : ∀ b : Fin m → ℤ, Function.Periodic g (fun i => (b i : ℝ))) :
    FormApproximable (g ∘ transverse) ↔ FormApproximable g := by
  refine ⟨fun h => ?_,approximable_lift⟩
  have hm := hg.comp (transverse_preserving m).measurable
  have hb := h.truncations hm (ae_of_all _ fun _ => le_rfl)
  have ht : FormApproximation (truncate g) g := by
    intro ε hε
    filter_upwards [hb ε hε] with n hn
    exact (bound_transverse ((truncate_measurable hg n).sub hg)).mp hn
  exact ht.approximable (fun n => truncate_top hg n _) hg hp

end Shear

end

end JabinWang
