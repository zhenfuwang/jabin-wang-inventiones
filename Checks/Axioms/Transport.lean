import Checks.Drift.Shear
import JabinWang.Theorem1PDE

/-!
# Distributional drift, two-stage approximation and Theorem 1
-/

#print axioms JabinWang.DistributionalDivergence.externalField
#print axioms JabinWang.ExternalTests.integrable_inner
#print axioms JabinWang.externalTests_of_ae
#print axioms JabinWang.TestedCurrent.actions
#print axioms JabinWang.FiniteExternalActions.coordinate
#print axioms JabinWang.finiteExternalActions_of_regular
#print axioms JabinWang.DistributionalEntropySolution.externalTests
#print axioms JabinWang.KernelSplit.driftEnvelope
#print axioms JabinWang.DriftEnvelope.time_integrable
#print axioms JabinWang.DriftEnvelope.marginals
#print axioms JabinWang.KernelSplit.source_eq
#print axioms JabinWang.ReferenceTimeEquation.split
#print axioms JabinWang.SobolevReference.meanPairing_of_integrable
#print axioms JabinWang.SobolevReference.kernelActions_of_integrable
#print axioms JabinWang.material_slab
#print axioms JabinWang.material_slab_congr
#print axioms JabinWang.materialLog_of_derivatives
#print axioms JabinWang.ReferenceSlab.extendMaterial
#print axioms JabinWang.WeakPartial.timeAverage
#print axioms JabinWang.WeakPartial.timeAverage_bound
#print axioms JabinWang.HasLocalExpMoment.timeAverage
#print axioms JabinWang.timeAverage_weighted
#print axioms JabinWang.iterated_time_limit
#print axioms JabinWang.iterated_hessian_limit
#print axioms JabinWang.iterated_gradient
#print axioms JabinWang.iterated_trace
#print axioms JabinWang.IteratedApproximation.diagonal
#print axioms JabinWang.LogTestClosure.of_iterated
#print axioms JabinWang.MaterialLog.averaged
#print axioms JabinWang.MaterialLog.marginal
#print axioms JabinWang.MaterialLog.closure
#print axioms JabinWang.EntropySolutionOnTests.material_steps
#print axioms JabinWang.divergenceCost_same
#print axioms JabinWang.theorem1_ae_with_cost
#print axioms JabinWang.theorem1_material_slab
#print axioms JabinWang.theorem1_of_external_tests
#print axioms JabinWang.theorem1_divergence
#print axioms JabinWang.BoundedDivergence.distributional
#print axioms JabinWang.hessianSlope_iff_size_le
#print axioms JabinWang.hessianSlope_of_size
#print axioms JabinWang.theorem1_torus_pde
#print axioms JabinWang.Checks.singularShear_current
