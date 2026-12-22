# Seven fourths on top of the five-thirds library

This note describes the `SevenFourths` library. It is built on the modular five-thirds sources and does not change them. It follows the latest seven-fourths note in the project (v8, the cost-ladder version).

## What is checked

**Conditional main theorem.** [`Run.seven_fourths`](../SevenFourths/Main.lean) is the seven-fourths analogue of `Run.five_thirds` in [FiveThirds](../RangeParity/FiveThirds.lean). For a `Run` with expected cost `z.cost`,

$$|E|^{7/4}\le 400\cdot 4R(C+1)\cdot \mathbb E[\text{cost}],$$

provided `z.Simulates74 R C` holds. Only the budgets change relative to the five-thirds hypothesis `Simulates`.

| | five thirds | seven fourths |
| --- | --- | --- |
| scale | $K v^3\le D$ | $K v^4\le D$ |
| required words per path and epoch, $h$ | $v^2$ | $v^3$ |
| width of the test window | $h=v^2$ | gap budget $a=h/s=v^2$, with $s=v$ rates |
| tests per path and epoch | $h^2=v^4$ | $4v^5\ge(a+1)(h+1)$ |
| decoder degree | $C v^3$ | $C v^4=(Cv)\,v^3$ |

The game side is reused unchanged: `Experiment.rate_lt` is applied with coefficient `C·v`, so the selector, presentation and moment bounds of the five-thirds library supply the contradiction. The new epoch selection is `Run.cheap_epoch74`, and `Traffic.Trace.badCaps_charge` shows that a window of width $a$ lets a test cap of $(a+1)(H+1)$ cost no more than the change cap $H$.

**The new finite lemmas of the seven-fourths protocol.**

| Paper (v8) | Lean |
| --- | --- |
| Fact *Forcing*: $\mathbb E Z_R=1$, $\mathbb E Z_RZ_{R'}=p^{-\lvert R\cap R'\rvert}=\sum_{I\subseteq R\cap R'}(p^{-1}-1)^{\lvert I\rvert}$, conditioning on $S\cap B$ | `Forcing.E_Z`, `Forcing.E_Z_mul`, `Forcing.inv_pow_eq_sum`, `Forcing.E_condition` (via `Forcing.E_indep`) |
| Lemma *Second moment*, exact form and the overlap bound | `Forcing.var_Y`, `Forcing.var_le`, with `subset_sum` and `binomial_tail` for $\sum_{\emptyset\ne I}\varepsilon^{\lvert I\rvert}=(1+\varepsilon)^{\lvert R\rvert}-1\le 2\lvert R\rvert\varepsilon$ |
| Cauchy–Schwarz step in Lemma *Missed forecasts* | `Forcing.cauchy_schwarz` |
| $r(1-r)^{2N_p}\le 1/N_p$ in Lemma *Missed forecasts* | `missed`, `missed_sqrt` |
| Lemma *Mass bound*: each slot costs $1+\tau$, and $(1+\tau)^T\le 2$ | `Branching.mass_le`, `Branching.total_mass_le`, `forecast_step`, `growth_le_two` |
| Proposition *Coverage*: the gaps $(z-50,z+50]$ are disjoint, so some rate has at most $\lfloor h/s\rfloor$ gap positives, and an uncovered positive is smooth at every rate | `good_rate`, `gap_budget`, `smooth_of_uncovered`, `trichotomy` |
| Step 5: Chebyshev degree $O(\sqrt{N_eJ})$ with $N_e=4kv^5$, $J=kv^3$, so $\sqrt{N_eJ}=2kv^4$ | `SevenFourths.batch_filter` (reuses `Damping.P`) |
| Cost ladder: $z_1h+O(\sqrt{N_eJ})/k=O(sh+h\sqrt{h/s})=O(v^4)$ | `price`, `visit_cap`, `budget_product`, `degree_shift` |
| $h^{4/3}=\Omega(\ell)\Rightarrow t=\Omega(D^{7/4})$ as a real power | `SevenFourths.exponent`, `choose_fourth` |

`AuditSevenFourths.lean` prints the main statements and checks that all of them use only `propext`, `Classical.choice` and `Quot.sound`. Its output is in [audit-seven-fourths.txt](audit-seven-fourths.txt).

## What is not checked yet

The five-thirds library goes on to *construct* its simulation from an arbitrary adaptive machine (`FirstMask`, `FirstReplay`, `Overlay`, `MachineBound` and the files they use). The seven-fourths version of that construction is not formalized. It would build, from the machine, the forecasts $\pi_{z,j}$, the marks from $N_p$ trials per slot and rate, the covered pairs and flags on $s$ preliminary tapes, the branching simulation and the final replay with intrinsic certification, and check that this satisfies `Simulates74`. The lemmas above are the probabilistic ingredients of that construction, but they are stated on abstract finite laws (a kernel chain, a product tape law, a weighted family of paths). Connecting them to the machine execution is the remaining work. So the end-to-end statement for arbitrary machines, the analogue of `Online.arbitrary_tapes`, is still the five-thirds one.
