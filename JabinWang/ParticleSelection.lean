import JabinWang.Proposition1Energy
import JabinWang.VersionEstimate

/-!
# Selecting particle laws without a reference equation

Use the uniform bound on absolute entropy in (9) for weak compactness.
The constant density is only a comparison density for this step. It
need not solve the mean-field equation.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t s σ σN B : ℝ}

theorem uniformTraceReference (d : ℕ) (t : ℝ) :
    TraceReference (fun (_ : ℝ) (_ : Cell d) => 1) t 1 :=
  ⟨continuousOn_const, zero_lt_one, fun _ _ => ⟨fun _ => le_rfl, by simp⟩,
    ⟨0, fun _ _ _ => by simp⟩, measurable_const, fun _ _ _ _ => rfl,
    ⟨0, fun _ _ _ _ => by simp⟩⟩

theorem UniformParticleEntropy.restrict (h : UniformParticleEntropy ρ t)
    (hs : s ≤ t) : UniformParticleEntropy ρ s := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) hB⟩

theorem InteriorEntropySolution.uniform_absolute (h : InteriorEntropySolution ρ w e F f κ σN t)
    (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e) :
    UniformParticleEntropy ρ t := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  refine ⟨logPairing m (ρ 0) (ρ 0) + N * t * productionRate κ f σN, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.fisher, h.dissipation, h.entropy]
    with s hs hf hdiss hent
  have hb := h.testing.production hs hσ le_rfl he hk hd hF hf hdiss
  refine ⟨hent, le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg N)) (productionRate_nonneg κ f hσ)))⟩
  exact (le_add_of_nonneg_right (mul_nonneg (half_pos hσ).le (scoreEnergy_nonneg _ _))).trans hb

theorem InteriorEntropySolution.absolute_traces (hN : 0 < N) (ht : 0 < t)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : InteriorEntropySolution ρ w e F f κ σN t) (hu : UniformParticleEntropy ρ t) :
    ∃ q B, ClosedTraces ρ q (fun _ _ => 1) t (fun _ => B) := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hshort (u) (hu : u ∈ Ioo 0 t) :=
    h.restrict hu.1.le hu.2 e.orthonormal hn (kernelSplit_chosen hk hd) hF.measurable
  have hex : ∃ p, InteriorJoint ρ p t := by
    refine InteriorJoint.of_local ht fun u hus => ?_
    have ha := hshort u hus
    have hb := ha.equation.joint.balance hus.1 ha.measurable ha.nonneg ha.mass
    exact hb.jointLimit hus.1 ha.measurable ha.nonneg ha.mass (hu.restrict hus.2.le)
  obtain ⟨p, hj⟩ := hex
  obtain ⟨B, hB⟩ := hu
  have ha : AEEntropyBound ρ (fun _ _ => 1) t (fun _ => B / N) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hB] with s hs he
    refine ⟨ae_of_all _ (h.nonneg s), h.mass s hs, ?_, ?_⟩
    · simpa [productDensity] using he.1
    · simpa [particleEntropy, normalizedRelativeEntropy, productDensity] using
        div_le_div_of_nonneg_right he.2 (Nat.cast_nonneg N)
  obtain ⟨q, hq⟩ := hj.complete ht hN (uniformTraceReference d t) continuous_const ha
  exact ⟨q, B / N, hq⟩

/-- A representative for (8) and (9) requiring only the particle data.
The last law is an essential cluster, and every earlier law is an
essential limit. The same gradient witness works throughout. -/
theorem CompactEntropySolution.selection (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : CompactEntropySolution ρ w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    ∃ q, ParticleVersion ρ q t ∧ ClosedEntropySolution q w e F f κ σN t ∧
      ∃ B, ClosedTraces ρ q (fun _ _ => 1) t (fun _ => B) := by
  have hw := h.finite ht hσ e hk hd hF.measurable h0
  obtain ⟨p, hvp, hpart⟩ := (weakEntropySolution_iff ht.le e.orthonormal).mp hw
  obtain ⟨q, B, htr⟩ := hpart.absolute_traces hN ht e hk hd hF
    (hpart.uniform_absolute hσ e.orthonormal hk hd hF)
  have htq := hvp.symm.closed htr
  have hq := htq.version h.measurable
  exact ⟨q, hq, h.closed ht hσ e hk hd hF hq htq.nonneg htq.mass
    (fun _ _ hs => htq.essential hs), B, htq⟩

end JabinWang
