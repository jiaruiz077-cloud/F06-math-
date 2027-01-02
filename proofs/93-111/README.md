# Selected verification materials for papers 93–111

[Return to the bilingual catalogue · 返回双语目录](../../README.md)

The items below support specific arguments in the preprints. They do not constitute complete formalizations or independent peer review. Papers 110 and 111 present analytic arguments without a computational supplement. Generative AI contributed substantially to the mathematics, writing and verification programs.

下列附件只核验指明的论证环节。第 110、111 篇为纸面论证。有限算例、整型证书和形式化引理的适用范围各不相同。各文均未经同行评议，生成式 AI 实质参与了数学研究、写作及核验程序。

## Reproduction

Use a writable copy of the linked `anc` directory, keeping all its files together. Run the commands from that directory. The programs may write output files there. Use Python with assertions enabled, without the optimization flag. The reference environment used Python 3.13, SymPy 1.14.0 and NumPy 2.5.5. The two JavaScript entry points use Node.js and integer arithmetic. None of these checks requires a network service. Run one process at a time. Some large exact checks take several minutes.

The seven Lean modules below were checked with Lean 4.36.0. For files importing Mathlib, use a project with [Mathlib revision fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and its matching dependencies already built. For example, copy the module into the project root and run

```sh
lake env lean -j1 -DwarningAsError=true -o ActionBudget.olean ActionBudget.lean
lake env leanchecker -v ActionBudget
```

Substitute the chosen module name in both commands. Each file reports its theorem dependencies. All 33 statements were replayed with no axioms beyond the standard propext, Classical.choice and Quot.sound. Their interpretations and the arguments connecting them to the full results remain part of the paper proofs.

## Paper 93

[Area maps and small triangulations](93/anc). The face lists, marked outer faces and exact elimination bounds are specified in the article. The following commands reproduce rational root and sign tests, the two ten-vertex computations and the classification counts.

```sh
python verify_intervals.py
python verify_jacobian.py
python verify_faces_and_graph.py
node g10h_012.js
python r64_h_sectors.py
node g10i.js
python r64_count_audit.py
```

The other files are imported libraries. The nine-vertex computation gives real degree −2 on the positive embedding. The ten-vertex count splits 2,938 plane cases into 2,044 and 894, conditional on the criteria and classification arguments in the article. Reproducing the table does not establish those criteria or classify eleven-vertex graphs.

## Paper 94

[Split polynomial maps](94/anc). Run `python check.py` with SymPy for finite instances of the transversal correspondence, exact linear algebra and formal lifting. The general position assumption is essential. The common-bases approximation scheme is an external result.

## Paper 95

[Affine permutations](95/anc). Run `python verify.py` for all automorphisms and translations on eight small groups. CycleTest.lean proves strict comparison of sums and a change of cutoff. The orbit and integral module arguments are in the paper.

## Paper 96

[Local reports](96/anc). Run `python verify.py` and `python check_reread.py`. These evaluate finite examples and coefficient and median identities. The asymptotic advantage bound and its quantifiers over supports require the proof in the paper.

## Paper 97

[Two binary replies](97/anc). Run `python check.py` to test finite payoff constructions and uniform identities. The inverse characterization and asymptotic separation are analytic results.

## Paper 98

[Fractional cut covers](98/anc). Run `python check.py` with NumPy and `python verify.py`. The former includes numerical spectral examples. The latter checks finite projections and combinatorial identities. Neither certifies hardness for an arbitrary threshold.

## Paper 99

[Sparse product laws](99/anc). The integer certificates use a common file, finite_certificate.py. The programs verify the common file by its SHA-256 digest after normalizing CRLF to LF.

```sh
python finite_certificate.py
python coupled_lower_strict.py
python top_count_upper.py
python precision_replay.py
```

The last program uses a second recurrence and increased precision. The improved outward lower and upper comparisons at the two respective support sizes are 382927267 and 382923643 in billionths. These are finite inequalities at different sizes. They do not prove the asymptotic expansion or implement an exponentially large codebook.

## Paper 100

[Evaluation on the second Garcia–Stichtenoth tower](100/anc). Run `python check_full.py`, `python verify.py` with NumPy, and `python check_bridge.py 2 0`. For the larger example use `python check_bridge.py 3 14`. These tests compare finite-height basis computations, trace pairings, pole budgets and the local transports. No complexity bound follows from their runtimes.

## Paper 101

[Noisy optimum predictions](101/anc). Run `python verify.py` and `python verify_sharp.py`. The checks concern finite graph and label configurations, polynomial identities and numerical examples. The space lower bounds and transitions rely on the paper arguments.

## Paper 102

[Signed areas on spheres](102/anc). Run `python check.py` for the octahedral examples and `python sphere_base.py` for the finite induction base. The latter reads sphere_minors.json. It enumerates the sphere types on six through nine vertices by splitting the octahedron, matches all 147 marked edges and recomputes the absolute values of 613 nonzero minors. The remaining characteristics are covered by 136 witnesses over the field of order 16 and 52 over the field of order 27. The contraction argument and the general degree comparison remain paper proofs.

## Paper 103

[Split quadratics](103/anc). Run `python atoms_check.py` and `python field_check.py`. The second program revisits the 20 finite sampling disagreements. It saves the factor masks and witnesses in extension_witnesses.json. Nineteen systems have a further witness over the field of order four. All 20 have witnesses over the field of order 16. The algebraic independence theorem is not deduced from this sample.

## Paper 104

[Blackwell comparison](104/anc) · [Rational certificate appendix](104/Certificate.pdf). Keep the sixteen compressed data files in the cases subdirectory. Run `python verify.py --fixed` for the eleven-against-eleven result or `python verify.py --full --prior --negative` for both families, a second prior and deliberate corruption tests. The expected counts are 440 and 2,936 pairs, 17,600 and 315,752 scalar identities, 16 prior transports and 22 rejected corruptions. The family name open denotes the unrestricted rival size. Each witness has finite support. ActionBudget.lean checks four payoff and comparison statements. The upper bounds in the paper have separate geometric hypotheses and dependencies.

## Paper 105

[Kernel heights](105/anc). Run `python verify.py` and `python skew.py` with SymPy for cyclic and two-generator quotients. Frame.lean and SliceIndex.lean check rank and volume inequalities and the elementary identities used for the slice formula. The uniform asymptotic statement remains a paper proof.

## Paper 106

[Exterior shifting](106/anc). Run `python verify.py` to reconstruct the two face lists and the compound matrices. The torus certificates cover complementary sets of primes. For the projective plane the gcds are 1 and 32, and the additional triangle determinant is odd. The interpretation uses the homology lex-segment criterion in [Bulavka, Nevo and Peled](https://doi.org/10.4230/LIPIcs.SoCG.2026.25).

## Paper 107

[Elementary divisors](107/anc). Run `python verify.py` with SymPy and `python lenscheck.py`. Layers.lean verifies tail and layer identities. These computations do not prove the chain comparison for arbitrary manifolds.

## Paper 108

[Atiyah denominators](108/anc). Run `python verify.py`. TraceTest.lean and Denominators.lean check finite trace identities, factorial valuations and elementary divisibility constraints. The passage to completed group rings, rank comparison and center-valued traces are paper arguments.

## Paper 109

[Joint types and Gaussian noise](109/anc). Run `python orbit_check.py` with NumPy. The output includes numerical diagnostics for small tables. See also the [separate Johnson calculations for paper 87](../87-92/README.md#paper-87). The operator-norm and Gaussian-limit estimates are not inferred from these examples.
