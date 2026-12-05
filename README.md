# Interleaving independent query problems

**Read the paper** · [PDF](paper/paper.pdf) · [GitHub text](paper/paper.md) · [Typst source](paper/paper.typ)

A scheduler receives many independent copies of one finite problem, has a fixed total budget of yes/no probes, and must answer every copy correctly. The [one-copy entropy program](notes/QUERY-ENTROPY-PROGRAM.md) characterizes the optimal failure exponent. The [Lean endpoint](proofs/QueryEntropyProgram.lean) covers positive iid laws and budgets below the one-copy worst-case exact depth.

At the mean budget for a fair five-bit multiplexer, switching between copies increases limiting all-correct probability from 52.51% to 64.02%. The [worked example](notes/QUERY-FAIR-CENTRAL.md) and [width analysis](notes/QUERY-WIDTH-FRONTIER.md) give the model and proof. The many-copy Gaussian limit is a mathematical proof with component lemmas in Lean. The [verification inventory](notes/QUERY-CHECKPOINT.md) also indexes the worst-input separation, finite certificates and prior-work comparisons.

## Reproduction

Install Elan and Git, then run these commands from the repository root. The toolchain and mathlib revision are pinned. The first command retrieves mathlib build artifacts. The second checks the local Lean modules serially. The third runs the numerical and combinatorial checks with Python 3.

```sh
lake exe cache get
lake env python3 checks/verify_lean.py
bash checks/run.sh
```

The mathematical work, formalizations and internal proof reviews were developed with generative AI assistance. The linked reviews are project records.

To typeset the paper with Typst 0.15.2, run `typst compile --pdf-standard 1.7 paper/paper.typ paper/paper.pdf`.
