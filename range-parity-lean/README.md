# A five-thirds lower bound for dynamic 2D range parity in Lean 4

This project studies the number of probes needed to answer a one-bit query after point insertions. A dominance query at $(x,y)$ returns the parity of the number of points $(u,v)$ with $u\le x$ and $v\le y$.

**Formalization status** — Lean proves a finite lower bound under explicit simulation hypotheses. Constructing those witnesses for an arbitrary dynamic cell-probe implementation remains open in this repository.

## Main theorem

[RangeParity.Run.five_thirds_of_certificates](RangeParity/Certified.lean) bounds the expected query cost $t$ of a finite experiment with $D$ epochs. For natural numbers $R>0$ and $C\ge 0$, put $K=4R(C+1)$. If $D\ge K$ and the run satisfies [Run.HasCertificates](RangeParity/Certified.lean), then

$$
t \ge \frac{D^{5/3}}{200 K}.
$$

The [Run](RangeParity/Run.lean) structure includes accuracy at least $2/3$ and a charge to the probe count. Its [trace](RangeParity/Traffic.lean) requires disjoint changes across epochs and separated frequency windows for tests. The certificates supply a first-mask coupling, a presentation of each retained selector and a second-mask expansion.

For a family of runs, uniform bounds on $R,C$ give $t=\Omega(D^{5/3})$. Transferring this to $D=\Theta(\log n/\log\log n)$ also requires an epoch schedule. [Run.five_thirds_scale](RangeParity/FiveThirds.lean) handles the numerical transfer once the comparison with an external scale is supplied.

## Check the proof

The project pins Lean and mathlib to **v4.19.0**. With Git and [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) prints the two simulation hypotheses and the axiom dependencies of 16 results. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`. The audit makes it possible to inspect the hypotheses separately from the axiom report.

For a single-file reading copy, [ParityFiveThirds.lean](ParityFiveThirds.lean) contains the same 30 modules with only Std and mathlib imports. Check it separately in the same environment.

```sh
lake env lean -DwarningAsError=true ParityFiveThirds.lean
```

To use the modular library, import [RangeParity](RangeParity.lean). The single-file edition defines the same declarations, so choose one edition in a given Lean file.

```lean
import RangeParity

#check RangeParity.Run.five_thirds_of_certificates
#print RangeParity.Run.HasCertificates
#print axioms RangeParity.Run.five_thirds_of_certificates
```

## Why the exponent is five thirds

Choose the largest integer $v$ with $K v^3\le D$. A query has a budget of $v^2$ distinct changes and $v^4$ tests at a given epoch. Charging both kinds of budget violations to probes and averaging gives a single epoch with mass above $127/200$ if the expected cost is too small. The first mask loses at most $1/200$, leaving success probability above $0.63$.

For $k$ queries the polynomial uses $N=kv^4$ possible tests and $J=kv^2$ positive replies. The identity $\sqrt{NJ}=kv^3$ lets the static moment pay for the signed decoder. The query cost lower bound has scale $Dv^2$.

For a batch of size $k\ge16$, the lower and upper bounds on the same average signed agreement are $3(0.58)^k/4$ and $5(0.58)^k/8$. Their incompatibility rules out a cheap run with the specified witnesses.

## Guide to the proof

| Entry point | What Lean proves |
| --- | --- |
| [Geometry](RangeParity/Geometry.lean) | Distinct insertions and the parity identity for butterfly deposits, including interleaved outside deposits. The grid uses fixed-width coordinate blocks. |
| [Run.cheap_epoch](RangeParity/Run.lean) | An expected-cost alternative from accuracy, disjoint changes and separated frequency windows. |
| [FirstMask.Coupling.preserve](RangeParity/FirstMask.lean) | The loss from a missed change, a low-frequency test or a capped first sample. [Replay](RangeParity/Replay.lean) allows adaptive reads and writes. |
| [batch_filter](RangeParity/BatchFilter.lean) | An explicit polynomial with degree at most $165kv^3$, Boolean monomial coefficient one-norm at most $\exp(993kv^3)$, and signed tree error at most $\exp(-10kv^2)$. |
| [SecondMask.Expansion.error](RangeParity/SecondMask.lean) | Inversion of the final shared mask on adaptive plans and the error after imposing a message cap, given an exact expansion and numerical slack. |
| [Experiment.rate_lt](RangeParity/Experiment.lean) | Batch amplification, vertex loads, selector truncation and the comparison with the static bound. |
| [Exposure.small](RangeParity/Static.lean) | Private-edge cancellation, moment expansion and the cost of advice chosen from the hidden labels, under a conditional repeat-count hypothesis. |

The geometry and Boolean coefficient estimates are separate results. [Run.of_certificates](RangeParity/Certified.lean) derives [Run.Simulates](RangeParity/FiveThirds.lean) from the three witnesses above. [Run.five_thirds](RangeParity/FiveThirds.lean) then combines the epoch selection with the batch comparison.

## Interaction before the query

[Interaction.lean](RangeParity/Interaction.lean) permits an arbitrary well-founded protocol before the query is revealed. Bob can send messages of any size and can simulate the query after the reveal. Fix his side information and public randomness independently of the hidden bits. If Alice sends at most $a$ bits, at most $2^a$ final views are possible. The theorem `Exposure.interactive_small` applies the static moment bound to this decoder. It leaves open whether interaction can reduce the number of tests in the dynamic simulation.

## Remaining formalization

1. Construct `Run` from a dynamic memory model. Specify the interleaved stream and update tapes, bound the grid, and prove the probe charge, frequency windows, and number of usable epochs.
2. Build [the first-mask coupling](RangeParity/FirstMask.lean) from the actual query simulation. Verify its marginal identities, prefix budget and success on each retained trace.
3. Build [the presentation](RangeParity/Presentation.lean) for each retained selector. Identify the hidden bits and independent public data, implement the advice encoding, and prove the message count and the exposure hypotheses. [Repeats](RangeParity/Repeats.lean) includes a sufficient uniform digit argument.
4. Compile the Boolean expansion into the request plans on the same memory and public tape used by the presentation. Verify both expectation identities and substitute the actual message cap into the numerical bounds.

These are substantive obligations. The unrestricted cell-probe theorem and a stronger dynamic bound from interaction both remain outside the current formalization.
