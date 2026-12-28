import JabinWang.PeriodicObservedModel
import JabinWang.PeriodicCoordinateResolution

/-!
# Particle models determined by a set of spatial components
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

variable {μ ν : ℝ → Config N d → ℝ} {v : Fin N → SpaceTime N d → E}
  {G : Cell d → E} {f' : Cell d → ℝ} {θ : ℝ}

variable {A : (Config N d → ℝ) → Prop} {ξ : ℝ → Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d}

/-- The coefficient only reads the coordinates in the range of c. -/
def DependsOn (c : Fin m ↪ Fin d) (u : Cell d → ℝ) : Prop :=
  ∀ x y, (∀ j, x (c j) = y (c j)) → u x = u y

theorem DependsOn.drift (hH : ∀ j, DependsOn c (H j)) (hK : ∀ j, DependsOn c (K j))
    (a : Axis N d) : Retained c (smoothDrift H K a) := by
  intro x y he
  have hc (i : Fin N) (l : Fin m) : x i (c l) = y i (c l) := congrFun (congrFun he i) l
  refine congrArg₂ (· + ·) (hH a.2 _ _ (hc a.1)) (congrArg (· / (N:ℝ)) ?_)
  apply Finset.sum_congr rfl
  intro i _
  exact hK a.2 _ _ fun l => congrArg₂ (· - ·) (hc a.1 l) (hc i l)

/-- Only the retained velocity components are inspected by the weak
equation. All divergence contributions are still taken into account. -/
theorem DriftModel.coordinates (h : DriftModel f κ H K)
    (hH : ∀ j, DependsOn c (H j)) (hK : ∀ j, DependsOn c (K j))
    (hc : ∀ j, Component e F κ H K (c j)) :
    ObservedModel (N := N) (Retained c) e F f κ H K := by
  refine ⟨h,resolving_retained h.test (DependsOn.drift hH hK),fun φ hf hφ j => ?_⟩
  by_cases hj : j ∈ range c
  · obtain ⟨l,rfl⟩ := hj
    exact Or.inr (hc l)
  · exact Or.inl (hφ.zero hf hj)

/-- Selection of a single spatial direction, in every particle. -/
def singleAxis (j : Fin d) : Fin 1 ↪ Fin d :=
  ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩

theorem DriftModel.single (h : DriftModel f κ H K)
    (hH : ∀ l x y, x j = y j → H l x = H l y)
    (hK : ∀ l x y, x j = y j → K l x = K l y)
    (hc : Component e F κ H K j) :
    ObservedModel (N := N) (Retained (singleAxis j)) e F f κ H K :=
  h.coordinates (fun l x y he => hH l x y (he 0))
    (fun l x y he => hK l x y (he 0)) (fun _ => hc)

theorem DependsOn.partial (h : DependsOn c u) (l : Fin d) : DependsOn c (cellPartial l u) := by
  intro x y he
  have hz : (fun z => u (z + (x-y))) = u := by
    funext z
    exact h _ _ fun r => by simp only [Pi.add_apply,Pi.sub_apply,he,sub_self,add_zero]
  have hf : fderiv ℝ (fun z => u (z + (x-y))) y = fderiv ℝ u (y+(x-y)) :=
    fderiv_comp_add_right (x-y)
  rw [hz,add_sub_cancel] at hf
  exact congrArg (fun f : Cell d →L[ℝ] ℝ => f (Pi.single l 1)) hf.symm

theorem DriftModel.pairs (hK : ∀ j, PeriodicTest (K j)) :
    DriftModel 0 (functionKernel K) 0 K := by
  have hH : ∀ j, PeriodicTest ((0 : Fin d → Cell d → ℝ) j) :=
    fun _ => ⟨contDiff_const,fun _ _ => rfl⟩
  have hz : classicalDivergence (0 : Fin d → Cell d → ℝ) = 0 := by
    funext x
    simp [classicalDivergence,cellPartial]
  rw [← hz]
  exact DriftModel.smooth hH hK

end PeriodicFlow

end JabinWang
