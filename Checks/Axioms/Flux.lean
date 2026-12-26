import JabinWang.Theorem1Flux
import Checks.Flux

/-!
# Torus derivatives, the flux equation and the entropy estimate
-/

#print axioms JabinWang.periodic_ae_of_cell
#print axioms JabinWang.cellPartial_periodized
#print axioms JabinWang.periodized_pairing
#print axioms JabinWang.PeriodicTest.exists_compact_lift
#print axioms JabinWang.weak_partial_cell
#print axioms JabinWang.torusPartial_iff
#print axioms JabinWang.torusSobolev_iff
#print axioms JabinWang.SpatialSobolev.canonical
#print axioms JabinWang.SpatialSobolev.canonicalHess_eq
#print axioms JabinWang.SpatialSobolev.diffusion_pairing
#print axioms JabinWang.CellLp.conv_pair
#print axioms JabinWang.SpatialSobolev.conv_grad_pair
#print axioms JabinWang.KernelSplit.mean_weak_divergence
#print axioms JabinWang.SpatialSobolev.transport_pairing
#print axioms JabinWang.SpatialSobolev.flux_pairing
#print axioms JabinWang.KernelSplit.velocity_divergence
#print axioms JabinWang.KernelSplit.source_pairing
#print axioms JabinWang.KernelSplit.source_slice
#print axioms JabinWang.TorusTimeEquation.toCover
#print axioms JabinWang.TorusTimeEquation.ofCover
#print axioms JabinWang.torusFlux_iff_time
#print axioms JabinWang.torusFlux_iff_referenceTime
#print axioms JabinWang.KernelSplit.splitSource_integrable
#print axioms JabinWang.TorusFluxEquation.mass
#print axioms JabinWang.TorusReferenceData.slab
#print axioms JabinWang.TorusReferenceData.test_integrable
#print axioms JabinWang.theorem1_torus_flux
#print axioms JabinWang.Checks.uniform_torusFlux
#print axioms JabinWang.Checks.singularShear_torusFlux
