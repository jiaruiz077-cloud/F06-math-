# Proof supplements for papers 87–92

[Catalogue · 双语论文目录](../../README.md#probability-graph-spectra-and-lie-algebras)

The six papers contain paper proofs. The Lean files verify 18 supporting results, including finite certificates and inequalities over the reals. Their scope is specified below. The computations also include diagnostic examples with no bearing on the validity of a general theorem. Generative AI contributed substantially to the mathematics, writing and code.

六篇论文的完整证明仍需数学审阅。下列 18 个 Lean 结果只覆盖标明的步骤。有限算例用于发现错误，不能替代一般性证明。生成式 AI 实质参与了研究、写作和代码编制。

## Reproduction

Run the following commands from this directory. The scripts create temporary working directories and do not install dependencies or fetch files.

```sh
python reproduce.py
python reproduce.py --extended
```

The first command uses the Python 3.10+ standard library and runs 11 checks. The second runs those checks and two more. The full run was tested with Python 3.13, SymPy 1.14.0 and NumPy 2.5.5. Use Python with assertions enabled. [Expected outputs](expected.json) are SHA-256 digests of sorted, compact JSON. The two scripts for paper 89 use lists of printed lines. The sampled matrix checks use only their data rows. A changed digest requires inspection of the data, especially after a change of dependencies. Each script in [checks](checks) can also be run on its own in a writable copy.

Use Lean 4.36.0 with its matching leanchecker. Substitute your local directories in the commands below. The first command needs only the Lean toolchain. The full command requires an existing build of [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its matching dependencies in a Lake packages directory.

```sh
python lean/replay.py --bin /path/to/lean/bin --core-only
python lean/replay.py --bin /path/to/lean/bin --packages /path/to/project/.lake/packages
```

The [replay script](lean/replay.py) compiles each file with warnings treated as errors, checks every theorem’s reported axioms, and replays the module with leanchecker. The four integer modules use no axioms. The two real-analysis modules permit only propext, Classical.choice and Quot.sound. The directory contains source files only. No compiled Lean objects are needed from this repository.

## Paper 87

The first-two-degrees question appears in [Koshelev, Conjecture 1](https://arxiv.org/pdf/2609.07887#page=3).

[Johnson.lean](lean/Johnson.lean) proves the finite comparison from the binomial eigenvalue formula for 637 triples, including the exception (12, 3, 2). The [integer programs](checks/87) compare Lagrange interpolation with direct polynomial expansion across 540 polynomials and 45,360 coefficients. A separate three-term recurrence checks distances through n = 150. The degree bounds behind interpolation, the extension to all parameters and the multislice reduction are paper arguments.

## Paper 88

The threshold range considered here is a subcase of [Meester, Conjecture 1](https://arxiv.org/pdf/0808.1669#page=15).

[Tail.lean](lean/Tail.lean) proves the finite scalar inequalities for n = 3 through 99 by cross-multiplication. The [rational calculations](checks/88) include a separate finite grid of distributions. The optimization over laws, the equality cases and the large-n estimates remain paper arguments.

## Paper 89

The target is the finite list in [Meester, pp. 15–16](https://arxiv.org/pdf/0808.1669#page=15).

[Seven.lean](lean/Seven.lean) checks the integer witness, seven binomial tests and 288 endpoint-product bounds. [Envelope.lean](lean/Envelope.lean) proves the real binary parameter bounds and the Bernstein averaging inequality. [Bridge.lean](lean/Bridge.lean) uses these results to prove that the 36 real Bernstein polynomials defined by the integer tables stay strictly below the common ceiling on the entire unit interval, while the witness exceeds it. The probabilistic interpretation of the integer counts, the reduction to the breakpoints and the second disproof in Section 3 remain paper arguments. The [two calculations](checks/89) use rational products and Sturm sequences respectively.

## Paper 90

For the question about nonsymmetric unimodal densities, see the Remarks in [Shmalo’s source](https://github.com/yspennstate/complete-mixability-norm-converse/blob/433fe43c07f65df9b08b3dd320ccc6c46b2c27f3/paper/main.tex) accompanying the [deposited preprint](https://doi.org/10.5281/zenodo.24199975).

[Mixability.lean](lean/Mixability.lean) checks scaled moments, eight positive coefficients and the strict stop-loss violation. The stop_loss theorem in [Envelope.lean](lean/Envelope.lean) proves the pointwise inequality for a triple with constant sum. The [rational calculation](checks/90) checks the polynomial data. The identification of the integrals and the order characterization remain paper arguments.

## Paper 91

For the sampling model, see [Feige, Langberg and Schechtman](https://doi.org/10.1137/S0097539703431391).

The barrier_update theorem in [Envelope.lean](lean/Envelope.lean) proves the scalar trace inequality under its stated hypotheses. The [exact calculations](checks/91) include small instances of deterministic selection at N = 5 and 8. They test conditional scores, barrier inequalities and final matrix certificates. The matrix reduction, the asymptotic exponent and the analysis of the sampling models remain paper arguments.

## Paper 92

The class-two theorem and higher-class questions are discussed by [Cagliero and Rojas](https://arxiv.org/pdf/2006.04676#page=3).

The small_rank and large_rank theorems in [Envelope.lean](lean/Envelope.lean) bound the two compression exponents conditional on the rank count. The [finite-field checks](checks/92) include small rank distributions and 72 trials at the stated width with 72 deliberately undersized controls. The general rank estimate, the Lie constructions, genericity and the characteristic threshold remain paper arguments.
