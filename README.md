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
