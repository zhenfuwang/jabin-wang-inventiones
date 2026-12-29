import JabinWang.JFA.KineticScheme
import JabinWang.JFA.ExchangeLimit

/-!
# Permutation symmetry of the particle approximations

A permutation acts on the particle index of the velocity noise and
leaves its direction index unchanged. The step averages over all
vertices, so a change of the noise variable preserves the density.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N d : ℕ} {M τ T : ℝ} {K : V → V → V}
    {e : OrthonormalBasis (Fin d) ℝ V} {p : (Fin N → Phase V) → ℝ}

def relabelNoise (d : ℕ) (a : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N × Fin d → Bool) where
  toFun ω j := ω (a j.1,j.2)
  invFun ω j := ω (a.symm j.1,j.2)
  left_inv ω := by funext j; simp
  right_inv ω := by funext j; simp

theorem relabel_force (K : V → V → V) (a : Equiv.Perm (Fin N)) (x : Fin N → V) (i : Fin N) :
    particleDrift id K N 0 (x ∘ a) i = particleDrift id K N 0 x (a i) := by
  unfold particleDrift
  congr 1
  simp only [id_eq,Function.comp_apply]
  apply add_right_cancel (b := K (x (a i)) (x (a i)))
  rw [Finset.sum_erase_add _ (fun j => K (x (a i)) (x (a j))) (Finset.mem_univ i),
    Finset.sum_erase_add _ (fun j => K (x (a i)) (x j)) (Finset.mem_univ (a i))]
  exact Equiv.sum_comp a (fun j => K (x (a i)) (x j))

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} [SigmaFinite dx] [dv.IsAddHaarMeasure]
    {D : Translations dx} {hK : BoundedForce K M} {hn : 0 < N}

theorem relabel_kick (h : ℝ) (a : Equiv.Perm (Fin N)) (ω : Fin N × Fin d → Bool)
    (z : Fin N → Phase V) (hp : Density (iid (dx.prod dv) N) p) :
    let R := (liouville D dv e τ hn hK).rule h
    (R.kick p hp (relabelNoise d a ω)).back (z ∘ a) = (R.kick p hp ω).back z ∘ a := by
  funext i
  refine Prod.ext rfl ?_
  have he := relabel_force K a (fun j => (z j).1) i
  change (z (a i)).2 - (h • particleDrift id K N 0 ((fun j => (z j).1) ∘ a) i +
    amplitude τ h • noise e (relabelNoise d a ω) i) =
    (z (a i)).2 - (h • particleDrift id K N 0 (fun j => (z j).1) (a i) +
      amplitude τ h • noise e ω (a i))
  rw [he]
  rfl


theorem exchangeable_kick (h : ℝ) (hp : Density (iid (dx.prod dv) N) p)
    (hx : ExchangeableDensity (dx.prod dv) p) :
    ExchangeableDensity (dx.prod dv) (advance
      (((liouville D dv e τ hn hK).rule h).kick p hp) p) := by
  intro a
  let S := ((liouville D dv e τ hn hK).rule h).kick p hp
  have ha (ω) := (S ω).inverse.quasiMeasurePreserving.ae (hx a)
  filter_upwards [ae_all_iff.mpr ha] with z hz
  change (𝔼 ω, p ((S ω).back (z ∘ a))) = 𝔼 ω, p ((S ω).back z)
  rw [Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,
    ← Equiv.sum_comp (relabelNoise d a) (fun ω => p ((S ω).back (z ∘ a)))]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [show (S (relabelNoise d a ω)).back (z ∘ a) = (S ω).back z ∘ a from
    relabel_kick h a ω z hp]
  exact hz ω

theorem exchangeable_pre (h : ℝ) (hp : Density (iid (dx.prod dv) N) p)
    (hx : ExchangeableDensity (dx.prod dv) p) (n : ℕ) :
    ExchangeableDensity (dx.prod dv) (((liouville D dv e τ hn hK).rule h).pre hp n) := by
  let R := (liouville D dv e τ hn hK).rule h
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Rule.pre_succ]
    have hu : ExchangeableDensity (dx.prod dv) (R.post hp n) :=
      exchangeable_kick h (R.pre_density hp n) ih
    intro a
    exact R.stream.inverse.quasiMeasurePreserving.ae (hu a)

theorem exchangeable_path {q : ℝ → (Fin N → Phase V) → ℝ}
    {hp : Density (iid (dx.prod dv) N) p}
    (hq : LimitPath (liouville D dv e τ hn hK).rule hp q T)
    (hx : ExchangeableDensity (dx.prod dv) p) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ExchangeableDensity (dx.prod dv) (q t) := by
  refine exchangeable_limit (hq.path.density t ht).integrable (hq.pre ht) ?_
  exact Eventually.of_forall fun n => exchangeable_pre (mesh n) hp hx (cell (mesh n) t)

end
end JabinWang.JFA.Split
