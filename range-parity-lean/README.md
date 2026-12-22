# Five thirds for dynamic 2D dominance parity

**AI-generated research experiment in Lean 4.** The main theorem [Online.arbitrary_tapes](RangeParity/Probability.lean) starts with a randomized adaptive cell-probe machine. It proves explicit bounds on the expected cost of a final query and on expected total work with interleaved queries. The proof constructs the epoch windows and simulation certificates internally.

A query at $(x,y)$ asks for the parity of the number of inserted points $(u,v)$ satisfying $u\le x$ and $v\le y$. Every insertion in the experiment is distinct. The machine sees the compressed points one at a time.

[Read the research note](docs/five-thirds-certificates-revised.pdf) · [TeX](docs/five-thirds-certificates-revised.tex) · [Audit](docs/audit.md) · [One-file proof](ParityFiveThirds.lean) · [Printed theorem types and axiom dependencies](docs/audit.txt)

## The checked result

Let $W$ be even and at least $2^{16384}$. Define

$$
S(W,d)=32(2d+1)(W^{128})^{4d+2}+1,\qquad
K=4\cdot16384\cdot4097,\qquad
Z=\left(\frac{\ln n}{1300\ln W}\right)^{5/3}.
$$

For $S(W,2^{36})\le n\le W^{128W}$ the proof chooses the inputs independently of the machine. Each experiment has its own accuracy hypothesis of at least $2/3$ on its randomly marked query, averaged over the input and the private tapes.

| Experiment | Extra cost assumption | Conclusion |
| --- | --- | --- |
| A final query after a hidden random insertion prefix | Expected work on the uninterrupted insertion stream is at most $8NLt_u$ and $8t_u\le W$ | $Z\le240000K\,\mathbb E Q$ |
| Interleaved insertions and queries | No per-operation cost cap | $nZ\le405600000K\,\mathbb E P$ |

$Q$ counts probes of the final query alone. $P$ counts all probes in the interleaved stream, including query writes. Both bounds hold for probability spaces of deterministic machines with integrable success and work statistics. No fixed tape has to meet the accuracy or cost bound by itself. For finite tape laws, [Online.final_query](RangeParity/ScaleTransfer.lean) and [Online.interleaved](RangeParity/Dynamic.lean) also derive the conclusions directly from per-input guarantees.

### Machine and distribution

- Each private tape chooses an [adaptive machine](RangeParity/Execution.lean) with arbitrary input-independent initial memory and register. A total decision tree sees its operation index, register and input. A read branches on the word returned. A write persists. The cost counter and write timestamps are private to the proof.
- There are $A$ addresses and $V$ possible cell values, with $AV+1\le 2^W$ and at most $2^W$ persistent register states. $W$ is an encoding budget. For full $w$-bit addresses and words take $W\ge 2w+1$ and allow enough bits for the persistent state. The final-query experiment also needs $W\ge 8t_u$.
- Choose the largest fitting depth $D$, let $L=2D$ and $N=\lfloor(n-1)/(32(L+1))\rfloor$. Each of $2N$ rounds deposits one independent bit at each depth, using four point insertions per bit. The final-query experiment stops after the insertions of a uniformly chosen round in the second half. Updates receive no advance notice of this mark.
- The interleaved experiment issues $L$ independent queries after the $4L$ insertions in each round. A uniformly chosen query in the second half is marked only for the analysis. The operation count $10NL$ lies in $[n/13,n]$.
- [LegalStream](RangeParity/LegalStream.lean) concatenates the lists actually passed to the insertion loops. It checks grid membership, distinctness and agreement of the target with dominance parity on each marked prefix.

## What changed

The earlier `TrialsModel.certificates` needed a `Window` for each epoch. [MachineBound](RangeParity/MachineBound.lean) now constructs those windows using the actual machine execution, a cyclic schedule of independent bits and the writes before the query. `Online.Params.certificates` supplies `Run.HasCertificates 16384 4096`. The [negative control](tests/Boundary.lean) explains why the abstract `Run` interface alone cannot do this.

[ManyQueries](RangeParity/ManyQueries.lean) preserves the effects of previous queries and [QueryAverage](RangeParity/QueryAverage.lean) justifies replacing the selected query by a fresh independent draw. [Horizon](RangeParity/Horizon.lean) prevents a loss between the grid size and the operation count. [Integrate](RangeParity/Integrate.lean) uses the gap $2/3-133/200=1/600$ to average the deterministic cost inequality.

## Scope

Appendix B of the note describes the formal proof. Sections 2–9 use one deposit per step and a separate tape-fixing argument. They give a paper route to the same exponent. Lean uses grouped rounds and explicit finite inequalities. Tabulating a general almost surely terminating program as total trees and taking asymptotic limits are paper arguments. The checked theorem starts at the decision-tree interface. It does not import an external cell-probe API.

## Seven fourths (partial)

The [SevenFourths](SevenFourths) library builds on these files toward the $D^{7/4}$ bound. [Run.seven_fourths](SevenFourths/Main.lean) proves $|E|^{7/4}\le 400\cdot4R(C+1)\,\mathbb E Q$ from an epoch simulation at the seven-fourths budgets: $v^3$ required words, a test window of width $v^2$ and decoder degree $Cv^4$. The library also checks the finite lemmas the seven-fourths protocol uses (forcing, second moment, forecasted branching, missed forecasts, coverage by $s$ disjoint gaps, the Chebyshev degree $2kv^4$). Building that simulation from an arbitrary machine is not formalized yet. See [the note](docs/seven-fourths.md) for the exact scope.

## Reproduce

Use Lean and mathlib v4.24.0. From the project root with Elan and Python 3.10 or newer installed, run

```bash
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean > audit.log
python3 scripts/check_axioms.py audit.log
lake env lean -DwarningAsError=true AuditSevenFourths.lean > audit74.log
python3 scripts/check_axioms.py audit74.log AuditSevenFourths.lean
python3 scripts/bundle.py --check
lake env lean -DwarningAsError=true ParityFiveThirds.lean
lake env lean -DwarningAsError=true tests/Boundary.lean
python3 tests/branch_check.py
```

The one-file version imports mathlib. It contains all project definitions, so compile it on its own. Edit the modular files first and regenerate it with `python3 scripts/bundle.py`. The included [GitHub workflow](../.github/workflows/lean.yml) automates the checks.

The archived checks used the Lean 4.24.0 frontend offline with cached dependencies. [Standalone output](docs/standalone.txt) and [the repeated-address test](docs/branch_check.txt) are included. A successful build verifies the formal statements. The research claims and model translation still merit independent scrutiny.

