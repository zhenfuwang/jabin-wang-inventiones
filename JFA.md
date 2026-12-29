# Mean field limit and propagation of chaos for Vlasov systems with bounded forces

Pierre-Emmanuel Jabin and Zhenfu Wang, *Journal of Functional Analysis*
**271** (2016), no. 12, 3588–3627.
[Published article](https://doi.org/10.1016/j.jfa.2016.09.014) ·
[Preprint and numbering](https://arxiv.org/abs/1511.03769v1) ·
[Lean entry point](JabinWang/JFA.lean)

Import `JabinWang.JFA` to work with the kinetic results. All names below
are relative to `JabinWang.JFA`, unless otherwise indicated. The
[Inventiones results](PAPER.md) use the parent namespace `JabinWang`.

## The kinetic fluctuation

For a phase point *z* = (*x*, *v*) write *S* for the velocity score
and *μ* for the probability law with density *f*. The position map is
denoted by *π*. The [definitions](JabinWang/JFA/Fluctuation.lean) give

```math
F(x)=\int K(x,\pi w)\,d\mu(w),\qquad
R_N=\frac{1}{N}\sum_{i,j=1}^N S(z_i)\cdot
  \bigl(K(\pi z_i,\pi z_j)-F(\pi z_i)\bigr).
```

For a convolution, take the two-point force to be the kernel at the
difference of its arguments. [`field_eq_spatial`](JabinWang/JFA/Kinetic.lean)
integrates out velocity. With the convention that the kernel vanishes
at zero, `remainder_eq` gives the off-diagonal formula after (1.14).
[`bounded_version` and `remainder_congr`](JabinWang/JFA/Kernel.lean)
explain why the convention matters for an essentially bounded force.

The velocity derivative is specified in distributions by ∇ᵥ*f* = *f S*.
This permits vacuum. A [smooth cutoff](JabinWang/JFA/VelocityCutoff.lean)
proves that an integrable weak derivative of an integrable function has
zero total integral. The spatial cancellation follows either from the
[weak derivative on velocity slices](JabinWang/JFA/WeakScore.lean) or
from the [joint weak derivative](JabinWang/JFA/JointScore.lean) on
Euclidean phase space. In the latter proof, smooth multipliers of
position and the fundamental lemma give zero velocity integral for
almost every position. The base measures need not be finite.

## Theorem 3 and Section 2

| Paper | Lean proof | Result |
| --- | --- | --- |
| Theorem 3 | [`theorem3_kinetic`](JabinWang/JFA/Kinetic.lean), [`theorem3_ae`](JabinWang/JFA/Kernel.lean) | The absolute exponential integral with the paper's threshold and numerical bound, including the choice of representative for an essentially bounded force. |
| Section 1.4 | [`exponential_iff_growth`](JabinWang/JFA/ScoreMoments.lean) | From (1.8) to linear moment growth with logarithmic dependence on the exponential integral, and conversely. |
| Lemma 1 | [`lemma1`](JabinWang/JFA/Variance.lean) | The mean of the remainder is zero under the independent law. |
| Lemma 2 | [`variance_identity` and `lemma2`](JabinWang/JFA/Variance.lean) | Orthogonality of distinct ordered pairs, then the bound by four times the squared force bound times the velocity Fisher information. |
| Lemma 3 | [`lemma3`](JabinWang/JFA/Cancellation.lean) | A singleton score label suffices even when it appears in force arguments. A singleton force label outside the left support also suffices. |
| Lemma 4 | [`lemma4`](JabinWang/JFA/Counting.lean) | The full chain of bounds for effective words of even or odd length. |
| Lemma 5 | [`right_count`](JabinWang/JFA/RightCount.lean), [`lemma5`](JabinWang/JFA/Counting.lean) | Exact count by positions of fresh labels. The upper bound omits the factor 2*k* and applies for 2*k* ≤ *N*. |
| Lemma 6 | [`lemma6`](JabinWang/JFA/Counting.lean) | Ordered compositions into positive parts by the [existing equivalence](JabinWang/Compositions.lean). |
| Propositions 3 and 4 | [`proposition3` and `proposition4`](JabinWang/JFA/Orders.lean) | Low-order sum and summable high-order tail, including the constant 5*e*² in the tail. |

The [all-orders proof](JabinWang/JFA/Theorem3.lean) also gives a
shorter route to Theorem 3. Let *M* bound the force and *A* bound the
ratios of the moment roots of the score to their orders. Subtracting
the mean field costs a factor two. The two centering identities then
allow the [joint-support count](JabinWang/Theorem4.lean) with the
envelope 2*M*‖*S*‖. With the paper's parameter the estimate reads

```math
r=8e^2 M A < 1,\qquad
\int e^{|R_N|}\,d\mu^{\otimes N}
\le \frac{2}{1-r^2}
\le 5+6\left(\frac{r}{1-r^2}\right)^2.
```

The moment bound before summation needs no smallness. To recover the
smaller constant in Proposition 4, `high_order` bounds the remainder
by a sum of independent row envelopes. At a tilt giving the geometric
ratio 2/5, the product exponential moment costs at most (5/3) to the
power *N*. For *N* < 3*k* this costs at most exp(2*k*).

## Verification

Run `lake build JabinWang.JFA` to build this part of the library, or
`lake test` for the [regression checks](Checks/JFA.lean) and the
[project-wide axiom audit](Checks.lean). The audit includes private
declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`.
