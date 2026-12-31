# Central control of faithful prime ideals in modular Iwasawa algebras

Jiarui Zhang · Lean 4 supplementary material

These sources cover the two algebraic results in Section 3 of the paper. They use a unital, possibly noncommutative ring, and allow zero divisors.

| Article | Lean statement | Inputs and conclusion |
|---|---|---|
| Lemma 3.1 | `F06.P44.scalar_on_domain` in Elimination.lean | A nonzero two-sided ideal D in a right Noetherian prime ring of characteristic p, with p prime. A map on D respects left and right multiplication and sends p-th powers to p-th powers. One prime-field scalar then works on the whole ideal. |
| Proposition 3.2 | `F06.P44.exists_prime_direction` in Relations.lean | A nonzero sub-bimodule of a finite product is closed under coordinatewise p-th powers of commuting tuples. The output is a nonzero prime-field direction, normalized to one at some coordinate, multiplied by an entire nonzero two-sided ideal. |

Scalar.lean proves the non-nilpotent witness and elimination from a product identity. Elimination.lean proves the required product identity by homogeneous factorization, including characteristic two. Relations.lean proves the minimal support argument. The closure assumption in Proposition 3.2 must be proved separately for the analytic relation module. That application is Lemma 5.2 in the paper. The files do not formalize Lemma 5.2 or Theorems A and B.

## Reproduction

Use Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with its matching prebuilt dependencies. The replay script uses only the Python standard library, Git, and the installed Lean tools. It does not install packages or download anything.

From an unpacked copy of this directory, use Python 3.10 or later. Supply the actual binary directory containing lean and leanchecker, and the directory containing the Mathlib checkout and its sibling packages.

```sh
python3 replay.py --bin /path/to/lean-4.36.0/bin --packages /path/to/project/.lake/packages
```

The script checks versions, compiles the modules in a temporary directory, displays source digests, inspects the printed axiom reports and replays each module with leanchecker. It depends on trusted prebuilt library artifacts. Replay uses Lean's own kernel over the imported environment. It does not rebuild or independently check all of Mathlib.

For a manual run in a matching Mathlib environment, include the current directory and the prebuilt library directories in LEAN_PATH. In this order, compile Scalar.lean, Elimination.lean and Relations.lean with `lean -DwarningAsError=true -o NAME.olean NAME.lean` and run `leanchecker -v NAME` for each module.

## License

The Lean and Python source files are licensed under the [Apache License, Version 2.0](LICENSE). Mathlib and Lean are external dependencies and retain their own licenses.
