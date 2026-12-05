# Erdős 23, n = 5

This checkpoint records Lean 4 progress on the claim that every triangle-free graph on 25 vertices has a bipartite subgraph obtained by deleting at most 25 edges. The original theorem still depends on a residual hypothesis. See the [problem statement](https://lefttosolve.com/p/Erdos23.erdos_23.variants.n5) and [agent brief](https://lefttosolve.com/p/Erdos23.erdos_23.variants.n5/agent.txt).

## Kernel-checked results

- The reduction rules out saturated counterexamples with at most 88 edges, with 90 or 91 edges, with at least 103 edges, or with maximum degree at least 10. The remaining edge counts are 89 and 92–102.
- At 92 edges, Lean rules out saturated counterexamples with minimum degree at least 6 and maximum degree at most 8. The replay checks the SAT traces and the integer certificates used in the linear bounds. A separate checked reduction excludes maximum degree 9 when the minimum degree is at least 7.
- The 89-edge certificate has completed Lean replays for subsets of the order-eight host graphs and all 107 order-seven host graphs used for the lift. The [89-edge audit](audit/89-progress.log) and [host manifest](audit/89-90-agent-manifest.json) identify the checked declarations. An exact arithmetic calculation found strictly negative scores for all 410 order-eight hosts. The full order-eight Lean replay remains open.
- Additional checked results include the degree-four catalogue at 91 edges, two 95-edge degree-four exclusions, the 25-to-24 vertex deletion reduction, and host and analytic lemmas for the 100-edge, 101–102-edge, and 24-vertex certificates. These latter host replays cover subsets of their catalogues.

[ExactN5DegreeNine.lean](problems/erdos-23/ExactN5DegreeNine.lean) states the original graph claim conditional on the remaining cases. [Erdos23PublicationAudit.lean](problems/erdos-23/Erdos23PublicationAudit.lean) checks that conditional statement and audits the 90-, 91-, and partial 92-edge results. The [combined Lean log](audit/combined-91-and-92.log) records the accepted declarations and their axiom dependencies. The audited theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

## Replaying the certificates

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root, run the following in PowerShell with `lean` and `lake` on the path.

~~~powershell
lake update
lake exe cache get
.\problems\erdos-23\check.ps1 -Target Erdos23PublicationAudit
.\problems\erdos-23\check.ps1 -Target Erdos23Certificate89ProgressAudit
~~~

The first target includes the 90- and 91-edge closures and the 92-edge maximum-degree-eight certificate. The latter also has a standalone target, `WeightedSwitchBand92Proof`. The checker reuses up-to-date local build artifacts. A first build has thousands of modules. The recorded kernel audits were run with the locally built dependencies, and this snapshot includes the corresponding sources.

## Certificate data and drafts

[The status manifest](audit/status.json) records the scope of each certificate. The [certificate directory](certificates/) contains integer duals, SAT replay data, and host-score tables. Some tables and traces still await Lean replay, including the order-eight 89-edge completion, the later edge counts, and the 92-edge maximum-degree-nine profile. The [research directory](research/) preserves drafts and prior work outside the replay targets.

In the numerical degree-four data, the corrected 95-edge pure-double certificate is the file with `legacyrows-exact` in its name. A preliminary row set applied a balance relation outside its valid zero-credit case. The corrected table omits those rows and still awaits a complete Lean replay.

[SHA256SUMS](SHA256SUMS) lists the SHA-256 digests of the snapshot files. On a system with GNU coreutils, run `sha256sum -c SHA256SUMS` from the repository root to check integrity.

Left to Solve returned `reported_solved_elsewhere` and issued no desk lease for this problem. This branch records a research checkpoint. See the [desk instructions](https://lefttosolve.com/join.txt).
