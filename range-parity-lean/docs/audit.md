# Audit of the five-thirds certificate note

This review covers the simulation argument in the revised [note](five-thirds-certificates-revised.pdf) and the correspondence to the public Lean statements. It is an AI-assisted proof review. The [Lean output](audit.txt) records the types and axiom dependencies independently of the prose.

**Finding.** The bare abstract run is too weak to imply the certificates. The missing input was a realization of all epoch views by the same online computation. In the grouped-round proof that realization is derived from the machine. The top-level statement quantifies over the tape space, tape law and algorithm after choosing the distribution. It has no hypothesis about a sampling procedure, epoch view, advice decoder or simulation certificate.

## Where the original issue went

1. [Boundary](../tests/Boundary.lean) gives an abstract run that declares every output successful without making a probe. At sufficient depth the required certificate cannot hold for it.
2. [Execution](../RangeParity/Execution.lean) fixes the information available to a program. [LegalStream](../RangeParity/LegalStream.lean) checks the concatenated insertion lists and identifies each true answer with dominance parity on the same prefix. [Inputs](../RangeParity/Inputs.lean) reorders independently sampled bits for each chosen epoch. The mark is hidden from the machine.
3. [Arena](../RangeParity/Arena.lean) constructs an epoch view. [MachineBound](../RangeParity/MachineBound.lean) assembles all those views from the same execution. The code computes the changes from the last writers and the test frequencies from the true request distribution.
4. The derived `Params.windows` supplies the argument to `TrialsModel.certificates`. The result `Params.certificates` has exactly the original conclusion `Run.HasCertificates 16384 4096` for the constructed run. The older conditional lemmas remain available as intermediate results.

## Review of the paper argument

| Step | What the audit checked |
| --- | --- |
| Coordinates and epochs, §§2–3 | The rank map is fixed using both bit alternatives. Each hidden cycle is a permutation of independent updates. Neither memory nor earlier answers are part of the independent outside data. The later patch includes query writes and the persistent state. |
| Tapes and truncation, §§3–4 | Fix common tapes on the finite input support. The cutoff includes a halt after the last allowed probe. A private cache changes only the analysis of the marked invocation. The extra charge excludes failed histories from retention while keeping them in the original probability law. |
| First mask, §§4–5 | Fix a **retained** query before forcing earlier changed addresses into the mask. This is what bounds the number forced by $h$. Dropping the retention restriction is justified only after bounding that term. The two summed errors are at most $W^{-10}$ and $W^{-14}$, before overflow. |
| Adaptive batch, §§6–7 | Count guessed test occurrences separately from distinct addresses. A missing sample entry aborts the plan. Redirecting that path or charging the same address twice would change the expectation. The coefficient exponents $996$ and $2656$ sum to $3652<4096$. |
| Advice and overflow, §8 | A failed first stage sends an abort symbol instead of the overfull packet. The second stage has an independent overflow symbol. Empty samples remain valid. The message is fixed before seeing the batch. Rejected rows remain in the law. |
| Static bound, §9 | Expose the current vertical digit only after the current group and all earlier repeat events are fixed. Apply the repeat estimate before conditioning on regularity. Fix the candidate message while averaging over the hidden bits, then sum over messages before taking the even root. |
| Exponent, Appendix A | The small-selector and filter estimates leave a strict gap. The mass threshold is $127/200$. The deterministic accuracy threshold $133/200$ leaves $3/100$. A budget $v$ of order $D^{1/3}$ with $Kv^3\le D$ yields the $D^{5/3}$ scale. |

The revision records the retained-query restriction, both packet failures, the tape convention, the width needed for encoding and the distinction between the two schedules. No additional simulation hypothesis was identified in these steps.

## What the formal proof does differently

The main paper uses four insertions per step, with one query per step in the mixed experiment. Appendix B and Lean group $L=2D$ deposits in one round. This matters for total work. Marking one query in a round with $4L$ insertions would lose a factor of $L$.

- **Density and writes.** Each mixed round has $L$ actual queries. [ManyQueries](../RangeParity/ManyQueries.lean) processes earlier columns before the marked query, then moves the remaining suffix to the next round boundary for accounting. The marked invocation has the same memory, register, trace and answer. [Interleaved](../RangeParity/Interleaved.lean) averages over the actual query table and uses the full-work bound for the sum of marked costs.
- **Filling the grid.** A minimal horizon sufficient for the deepest epoch can leave too few operations when $n$ lies between two depth thresholds. [Horizon](../RangeParity/Horizon.lean) increases the number of rounds and gives $10LN\le n\le130LN$. [ScaleTransfer](../RangeParity/ScaleTransfer.lean) checks the logarithmic comparison and absorption of the additive term for $D\ge2^{36}$.
- **Private randomness.** In the formal route, for each tape success $\gamma$ and nonnegative affine cost bound $C$, the deterministic argument gives $D^{5/3}(\gamma-133/200)\le C$. If $\gamma<133/200$ this follows from the sign. Integrate and use $2/3-133/200=1/600$. This avoids simultaneous good-tape assumptions for accuracy and work. [Probability](../RangeParity/Probability.lean) uses a general probability measure and integrable statistics.

The formal machine has total adaptive read/write trees. The paper's argument that reached paths of almost surely terminating programs on finite input support can be completed to such trees is outside the Lean statement. The asymptotic interpretation also uses the paper's parameter choices. The exact finite bounds are given in the [README](../README.md).

## Reproducibility

[Audit.lean](../Audit.lean) prints the public assumptions and representative internal types. The dependency checker permits `propext`, `Classical.choice` and `Quot.sound`. The [standalone source](../ParityFiveThirds.lean) is generated from the modules and checked separately. The [exact arithmetic test](../tests/branch_check.py) examines 221,184 mask cases and includes two deliberately faulty controls. It is a regression test for the branching convention.

