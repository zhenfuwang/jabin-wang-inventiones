import JabinWang.Theorem1Particle
import Checks.Particles

/-!
# From the particle equation to the entropy estimate
-/

#print axioms JabinWang.JointScore.weightedTests
#print axioms JabinWang.WeightedCoordinate.convolution
#print axioms JabinWang.RowReference.centering
#print axioms JabinWang.SobolevReference.rowApproximation
#print axioms JabinWang.ExternalCurrent.integrable_field
#print axioms JabinWang.ExternalCurrent.add_mean
#print axioms JabinWang.fisherGradient_of_joint
#print axioms JabinWang.jointScore_particleSlice
#print axioms JabinWang.UncenteredEntropySolution.configuration_eq
#print axioms JabinWang.UncenteredEntropySolution.moving_eq
#print axioms JabinWang.UncenteredEntropySolution.centered
#print axioms JabinWang.KernelSplit.particle_equations
#print axioms JabinWang.kernelEntropySolution_iff
#print axioms JabinWang.UncenteredEntropySolution.change_split
#print axioms JabinWang.uncenteredDrift_slices
#print axioms JabinWang.kernelParticleDrift_time
#print axioms JabinWang.movingSum_laplacian
#print axioms JabinWang.SpaceTimeParticleEquation.joint
#print axioms JabinWang.SpaceTimeParticleEquation.moving
#print axioms JabinWang.SpaceTimeEntropySolution.tested
#print axioms JabinWang.theorem1_particle
#print axioms JabinWang.theorem1_with_hessian_growth
