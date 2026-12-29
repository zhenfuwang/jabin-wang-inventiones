import JabinWang.JFA.TransportGradient

/-!
# Distortion of the two lifted kinetic shears
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}

variable {D : Translations dx} {dx₀ : Measure V} {B : ℝ} {l : V → V}
    [SigmaFinite dx] [dx₀.IsAddHaarMeasure] [dv.IsAddHaarMeasure]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem stream_lipschitz (hh : 0 ≤ h) (x y : Phase V) :
    dist (x.1 - h • x.2,x.2) (y.1 - h • y.2,y.2) ≤ Real.exp h * dist x y := by
  have hx : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hy : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  have he := (Real.one_le_exp hh)
  rw [Prod.dist_eq]
  refine max_le ((dist_sub_sub_le _ _ _ _).trans ?_) (hy.trans
    (le_mul_of_one_le_left dist_nonneg he))
  rw [dist_smul₀,Real.norm_of_nonneg hh]
  refine (add_le_add hx (mul_le_mul_of_nonneg_left hy hh)).trans ?_
  rw [add_comm,← add_one_mul]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) dist_nonneg

def streamLift (D : Translations dx) (dx₀ dv : Measure V) [dx₀.IsAddHaarMeasure]
    [dv.IsAddHaarMeasure] (hh : 0 ≤ h) :
    InverseLift D (dx₀.prod dv) (stream D dv h) (Real.exp h) where
  map z := (z.1 - h • z.2,z.2)
  preserve := (stream (flat dx₀) dv h).inverse
  positive := (Real.exp_pos _).le
  lip := stream_lipschitz hh
  commute x z := by
    rcases z with ⟨x,v⟩
    simp [add_sub_right_comm]
  agree _ := Or.inr rfl

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem kick_lipschitz (hh : 0 ≤ h) {b : V → V} (hb : 0 ≤ B)
    (hl : ∀ x y, dist (b x) (b y) ≤ B * dist x y) (η : V) (x y : Phase V) :
    dist (x.1,x.2 - (h • b x.1 + η)) (y.1,y.2 - (h • b y.1 + η)) ≤
      Real.exp (B*h) * dist x y := by
  have hx : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hy : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  rw [Prod.dist_eq]
  refine max_le (hx.trans (le_mul_of_one_le_left dist_nonneg (Real.one_le_exp (by positivity))))
    ((dist_sub_sub_le _ _ _ _).trans ?_)
  rw [dist_add_right,dist_smul₀,Real.norm_of_nonneg hh]
  refine (add_le_add hy (mul_le_mul_of_nonneg_left
    ((hl _ _).trans (mul_le_mul_of_nonneg_left hx hb)) hh)).trans ?_
  rw [add_comm,← mul_assoc,mul_comm h,← add_one_mul]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) dist_nonneg

def kickLift (e : OrthonormalBasis (Fin d) ℝ V) (τ : ℝ) (hm : dx.prod dv ≪ dx₀.prod dv)
    (hh : 0 ≤ h) (hp : Profile D dv L A p) (he : EnergyBound (dx.prod dv) p δ θ)
    (hK : BoundedForce (convolutionForce l) M) (hl : CompatibleKernel D l)
    (hb : 0 ≤ B) (hc : θ / δ * M ≤ B) (ω : Unit × Fin d → Bool) :
    InverseLift D (dx₀.prod dv) (((vlasov D dv e τ hK).rule h).kick p hp.toDensity ω)
      (Real.exp (B*h)) := by
  let b := field (lawOfDensity (dx.prod dv) p) Prod.fst (convolutionForce l)
  let η := amplitude τ h • noise e ω ()
  have hi (x y) : dist (b x) (b y) ≤ B * dist x y :=
    (field_lipschitz hm hp.toRegular hp.stable he hK hl x y).trans
      (mul_le_mul_of_nonneg_right hc dist_nonneg)
  have hc := (LipschitzWith.of_dist_le_mul (K := ⟨B,hb⟩) hi).continuous
  refine ⟨fun z => (z.1,z.2-(h • b z.1+η)),
    (accelerate dx₀ dv (fun x => h • b x+η)
      ((measurable_const.smul hc.measurable).add measurable_const)).inverse,
    (Real.exp_pos _).le,kick_lipschitz hh hb hi η,?_,fun _ => Or.inl rfl⟩
  intro x z
  have hx : b (z.1+(D.wrap x-x)) = b z.1 := hl.field p x z.1
  rcases z with ⟨z,v⟩
  simp at hx
  simp [hx]


end
end JabinWang.JFA.Split
