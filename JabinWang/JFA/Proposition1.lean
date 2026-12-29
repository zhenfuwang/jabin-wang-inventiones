import JabinWang.JFA.LiouvilleExistence
import JabinWang.JFA.TorusTransfer

/-!
# Proposition 1 of Jabin and Wang (JFA 2016)

The initial data and the force are the only inputs. The essential
bound on a convolution kernel suffices for both position spaces.
No value for the kernel at zero is prescribed.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem free_interior {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] (m : Measure Y) : (Boundary.free Y).Interior m :=
  ⟨univ,isOpen_univ,ae_of_all _ (fun _ => mem_univ _),fun _ _ h => False.elim h⟩

private theorem joint_haar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : Measure Y) [m.IsAddHaarMeasure] (N : ℕ) : (iid m N).IsAddHaarMeasure := by
  infer_instance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] [NoAtoms dx]
    {C : TorusCell V} {N d : ℕ} {τ r : ℝ} {k : V → V} {p : (Fin N → Phase V) → ℝ}
    (e : OrthonormalBasis (Fin d) ℝ V)

/-- Global Liouville solution on Euclidean phase space, with (1.7)
and arbitrary strictly positive moment order in (1.6). -/
theorem proposition1_ae (hk : MemLp k ∞ dx) (hn : 0 < N) (hτ : 0 ≤ τ) (hr : 0 < r)
    (hp : Density (iid (dx.prod dv) N) p)
    (hf : Integrable (fun y => p y * Real.log (p y)) (iid (dx.prod dv) N))
    (hi : Integrable (particleMoment r) (lawOfDensity (iid (dx.prod dv) N) p)) :
    ∃ q U, LiouvilleSolution (dx.prod dv) (convolutionForce k) e p q U τ r := by
  obtain ⟨l,hl,_,hb⟩ := bounded_version hk
  haveI := joint_haar (dx.prod dv) N
  obtain ⟨q,U,h⟩ := Split.liouville_exists e (Split.freePower dx) hb hn hτ hr hp hf hi
    le_rfl (free_interior _) (Split.flat_liouville dx dv e τ hb hn)
  exact ⟨q,U,h.initial,fun T hT => LiouvilleData.change_force hl (h.data T hT),
    h.continuous,h.entropy,h.moment,h.symmetry⟩

/-- Global Liouville solution for periodic positions and unrestricted
velocities. All integrals are taken over one cell per position. -/
theorem TorusCell.proposition1_ae (hk : C.Kernel dx k) (hn : 0 < N) (hτ : 0 ≤ τ) (hr : 0 < r)
    (hp : Density (iid (C.phase dx dv) N) p)
    (hf : Integrable (fun y => p y * Real.log (p y)) (iid (C.phase dx dv) N))
    (hi : Integrable (particleMoment r) (lawOfDensity (iid (C.phase dx dv) N) p)) :
    ∃ q U, LiouvilleSolution (C.phase dx dv) (convolutionForce k) e p q U τ r (C.jointFaces N) := by
  obtain ⟨l,hl,_,hb⟩ := bounded_version hk.lift
  haveI := joint_haar (dx.prod dv) N
  have hm : iid (C.phase dx dv) N ≤ iid (dx.prod dv) N := by
    rw [C.joint_eq]
    exact Measure.restrict_le_self
  obtain ⟨q,U,h⟩ := Split.liouville_exists e (Split.cellPower C dx) hb hn hτ hr hp hf hi
    hm (C.joint_inside dx dv N) (Split.cell_liouville C dx dv e τ hb hn)
  exact ⟨q,U,h.initial,fun T hT => TorusCell.LiouvilleData.change_force hl (h.data T hT),
    h.continuous,h.entropy,h.moment,h.symmetry⟩

end
end JabinWang.JFA
