import JabinWang.TorusReferenceData
import JabinWang.PowerReflection

/-!
# The Sobolev hypothesis of Theorem 1

For each finite exponent the bound, the good time set and the witnesses
for the weak derivatives may be chosen independently. The proof selects
a single exponent and transfers its estimates to the canonical Hessian.
-/

namespace JabinWang
open MeasureTheory Set Finset
open scoped ENNReal

variable {d : ℕ} {p : ℝ≥0∞} {f g : Cell d → ℝ} {M : ℝ}
  {r : ℝ → Cell d → ℝ} {t c : ℝ} {S : Set ℝ}

/-- A periodic component of an Lᵖ function on the unit cell. -/
structure CellLpAt (f : Cell d → ℝ) (p : ℝ≥0∞) (M : ℝ) : Prop where
  measurable : Measurable f
  periodic : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ))
  mem : MemLp f p (torusVolume d)
  bound : (eLpNorm f p (torusVolume d)).toReal ≤ M

/-- Componentwise W^{2,p} bounds with weak derivatives tested on the torus. -/
def TorusSobolevAt (f : Cell d → ℝ) (p : ℝ≥0∞) (M : ℝ) : Prop :=
  CellLpAt f p M ∧ ∃ (g : Fin d → Cell d → ℝ) (H : Fin (d * d) → Cell d → ℝ),
    (∀ j, CellLpAt (g j) p M ∧ TorusPartial f (g j) j) ∧
    ∀ k, let j := finProdFinEquiv.symm k
         CellLpAt (H k) p M ∧ TorusPartial (g j.1) (H k) j.2

/-- Reference data with a set of finite spatial exponents. The default
is the full range in Theorem 1. Mass conservation at positive times
follows from equation (2). -/
structure TorusReference (r : ℝ → Cell d → ℝ) (t c : ℝ) (S : Set ℝ := Set.Ici 1) : Prop where
  measurable : Measurable (Function.uncurry r)
  periodic : ∀ b : Fin d → ℤ, Function.Periodic (r 0) (fun j => (b j : ℝ))
  initial : (∫ x, r 0 x ∂torusVolume d) = 1
  lower : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d, c ≤ r s x
  spatial : ∀ p ∈ S, ∃ M, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Icc 0 t),
    TorusSobolevAt (r s) (ENNReal.ofReal p) M

/-- Twice the exponent used for the spatial embedding. -/
noncomputable def referenceExponent (d : ℕ) : ℝ := ((d + 1 : ℕ) : ℝ) * 2

theorem referenceExponent_mem (d : ℕ) : referenceExponent d ∈ Set.Ici 1 := by
  simp only [referenceExponent, Set.mem_Ici, Nat.cast_add, Nat.cast_one]
  linarith [Nat.cast_nonneg (α := ℝ) d]

theorem ofReal_referenceExponent (d : ℕ) :
    ENNReal.ofReal (referenceExponent d) = ((d + 1 : ℕ) : ℝ≥0∞) * 2 := by
  rw [referenceExponent, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]

namespace CellLpAt

theorem at_embedding (h : CellLpAt f (((d + 1 : ℕ) : ℝ≥0∞) * 2) M) : CellLp f M := by
  have hp : ((d + 1 : ℕ) : ℝ≥0∞) ≤ ((d + 1 : ℕ) : ℝ≥0∞) * 2 := by
    rw [mul_two]
    exact le_add_right le_rfl
  exact ⟨h.measurable, h.periodic, h.mem.mono_exponent hp,
    (ENNReal.toReal_mono h.mem.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hp h.mem.aestronglyMeasurable)).trans h.bound⟩

theorem congr (h : CellLpAt f p M) (he : g =ᵐ[volume] f) (hg : CellLp g M) :
    CellLpAt g p M := by
  have he' : g =ᵐ[torusVolume d] f := ae_restrict_of_ae he
  refine ⟨hg.measurable, hg.periodic, (memLp_congr_ae he').mpr h.mem, ?_⟩
  rw [eLpNorm_congr_ae he']
  exact h.bound

theorem square (h : CellLpAt f (((d + 1 : ℕ) : ℝ≥0∞) * 2) M) :
    CellLp (fun x => f x ^ 2) (M ^ 2) := by
  have he : eLpNorm (fun x => f x ^ 2) ((d + 1 : ℕ) : ℝ≥0∞) (torusVolume d) =
      eLpNorm f (((d + 1 : ℕ) : ℝ≥0∞) * 2) (torusVolume d) ^ 2 := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_ofNat,
      ENNReal.rpow_two] using
        eLpNorm_norm_rpow (μ := torusVolume d) (p := ((d + 1 : ℕ) : ℝ≥0∞))
          f (by norm_num : (0 : ℝ) < 2)
  have hm : Measurable (fun x => f x ^ 2) := h.measurable.pow_const _
  refine ⟨hm, fun b x => congrArg (· ^ 2) (h.periodic b x), ⟨hm.aestronglyMeasurable,
    he.trans_lt (ENNReal.pow_lt_top h.mem.2)⟩, ?_⟩
  rw [he, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h.bound 2

theorem hessian {D : InteractionFields (Cell d) d} (hp : 1 ≤ p) (hM : 0 ≤ M)
    (h : ∀ k, CellLpAt (D.hess k) p M) :
    CellLpAt (hessianSum D) p ((d * d : ℕ) * M) := by
  let g := fun k x => ‖D.hess k x‖
  have hg (k) : MemLp (g k) p (torusVolume d) := (h k).mem.norm
  have he : hessianSum D = ∑ k, g k := by
    funext x
    simp only [hessianSum, sum_apply, g, Real.norm_eq_abs]
  refine ⟨Finset.measurable_sum _ fun k _ => continuous_abs.measurable.comp (h k).measurable,
    ?_, ?_, ?_⟩
  · intro b x
    simp only [hessianSum, fun k => (h k).periodic b x]
  · rw [he]
    exact memLp_finset_sum' univ fun k _ => hg k
  · rw [he]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    refine (eLpNorm_sum_le (fun k _ => (hg k).1) hp).trans ?_
    calc
      _ ≤ ∑ _k : Fin (d * d), ENNReal.ofReal M := by
        refine sum_le_sum fun k _ => ?_
        rw [ENNReal.le_ofReal_iff_toReal_le (hg k).eLpNorm_ne_top hM]
        simpa only [g, eLpNorm_norm] using (h k).bound
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hM), sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]

end CellLpAt

/-- No joint choice of the slice derivatives is needed. Their high
moment is transferred to the derivatives obtained by mollification. -/
theorem TorusSobolevAt.canonical {s : ℝ} (hM : 0 ≤ M)
    (h : TorusSobolevAt (r s) (ENNReal.ofReal (referenceExponent d)) M) :
    TorusSobolev (r s) M ∧
    CellLp (fun x => hessianSum (kernelFields 0 0 (canonicalGrad r) (canonicalHess r) s) x ^ 2)
      ((((d * d : ℕ) : ℝ) * M) ^ 2) := by
  rw [ofReal_referenceExponent] at h
  obtain ⟨hf, g, H, hg, hh⟩ := h
  have hsp : SpatialSobolev (r s) (⟨0, 0, g, H⟩ : InteractionFields (Cell d) d) M :=
    ⟨hf.at_embedding, fun j => (hg j).1.at_embedding, fun k => (hh k).1.at_embedding,
      fun j => (torusPartial_iff hf.at_embedding (hg j).1.at_embedding).mp (hg j).2,
      fun k => (torusPartial_iff (hg _).1.at_embedding (hh k).1.at_embedding).mp (hh k).2⟩
  refine ⟨torusSobolev_iff.mpr ⟨_, hsp⟩, CellLpAt.square (CellLpAt.hessian ?_ hM ?_)⟩
  · exact one_le_mul_of_one_le_of_one_le (by simp) (by norm_num)
  · exact fun k => (hh k).1.congr (hsp.canonicalHess_eq k) (hsp.canonicalHess_cellLp k)

/-- One exponent supplies both spatial embedding and weighted testing. -/
theorem TorusReference.data (h : TorusReference r t c S) (hp : referenceExponent d ∈ S) :
    TorusReferenceData r t c ∧
    ∃ A, HessianPower (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t A := by
  obtain ⟨M, hM, hs⟩ := h.spatial _ hp
  have hh := hs.mono fun _ hq => hq.canonical hM
  exact ⟨⟨h.measurable, h.periodic, h.initial, h.lower, M, hM, hh.mono fun _ hq => hq.1⟩,
    _, hh.mono fun _ hq => hq.2⟩

end JabinWang
