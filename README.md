# Jabin and Wang on quantitative propagation of chaos

This Lean 4 project formalizes results from Pierre-Emmanuel Jabin and Zhenfu Wang,
“Quantitative estimates of propagation of chaos for stochastic systems with
$W^{-1,\infty}$ kernels,” *Inventiones Mathematicae* **214** (2018), 523–591.

[Journal article](https://doi.org/10.1007/s00222-018-0808-y) · [Preprint](https://arxiv.org/abs/1706.09564v3)

The first goal is the combinatorial argument in Section 3 and its use in the
proof of Theorem 3. The numbering below follows the preprint. The main
propagation of chaos theorem is still open in this project.

## Build

Install [Elan](https://github.com/leanprover/elan), then run these commands
from the repository root.

```sh
lake exe cache get
lake build
```

The toolchain and Mathlib versions are pinned to v4.24.0. Import
`JabinWang` to use the library.

## Section 3

The following results have Lean proofs. All names are in the `JabinWang` namespace.

| Paper | Lean result | Content |
| --- | --- | --- |
| Lemma 6 | [`choose_le_exp_div`](JabinWang/Exponential.lean) | Bound a binomial coefficient using a term of the exponential series. |
| Lemma 7 | [`card_positiveTuple`](JabinWang/Compositions.lean) | Count ordered compositions into positive parts. |
| Lemma 8 and (47) | [`card_multiplicity_eq_factorial`, `sum_multinomial`](JabinWang/Multinomial.lean) | Count words with given multiplicities, then sum over all signatures. |
| (48) | [`MultiIndex`, `multiplicity`, `effective`](JabinWang/MultiIndex.lean) | Represent words, their multiplicity vector and the set with no singleton labels. |
| Lemma 9 and (49) | [`card_effective_le_sum`, `sum_le_floor_bound`](JabinWang/Counting.lean), [`card_effective_le_exp`](JabinWang/EffectiveBound.lean) | Bound the number of effective words by counting supports. |

The paper numbers positions and labels starting at one. In Lean, a word is a
function `Fin p → Fin q`. A label is a singleton when its fiber has cardinality
one. Each label used by an effective word occupies at least two positions,
so the support has size at most $\lfloor p/2\rfloor$. The final bound in
(49) uses real powers and also covers odd lengths.
