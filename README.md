# Multi-order roABP-IPS over the binary field

This is the standalone Milestone B formalization of Theorem 1 in *A width-three CNF lower bound for roABP-IPS with logarithmically many orders*, v1, 30 December 2026. The top-level result is `MultiOrder.Lift.main_multiorder_roabp_ips`. Read it together with `MultiOrder.Lift.Outcome`. The lift and the bounds on its size precede the universal quantifiers over lists of orders and refutations. The statement requires no placement or expansion hypothesis from the caller.

## Reproduce the checks

Use Lean 4.37.1 and the included Lake manifest. Mathlib 4.37.1 is pinned at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the directory containing this file, use Bash with elan installed.

```bash
set -euo pipefail
mapfile -t modules < <(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' SemanticD4Core.lean SemanticD4/*.lean MultiOrder.lean MultiOrder/*.lean | sort -u)
test "${#modules[@]}" -gt 0
lake exe cache get "${modules[@]}"
lake build
lake env lean CheckAxioms.lean | tee actual-axioms.txt
diff -u Axioms.txt actual-axioms.txt
lake env lean PrintSignatures.lean > actual-signatures.txt
diff -u Signatures.txt actual-signatures.txt
```

The workflow in `.github/workflows/lean.yml` runs the cache, build and axiom checks on pushes to main and manual dispatch. The signature comparison is an additional local check. Local verification uses cached snapshots of the pinned dependencies. The archive excludes path overrides, build output and caches. The hosted workflow has not been run for this release.

`CheckAxioms.lean` preserves the 249 explicit reports from Milestone A. It enumerates declarations in the imported project modules under SemanticD4Core, SemanticD4 and MultiOrder, runs Lean's `#print axioms` on the remaining names, and checks every transitive axiom set with `collectAxioms`. The only permitted names are `propext`, `Classical.choice` and `Quot.sound`. The 1,415 reports include definitions and compiler-generated declarations. They are not a count of independent mathematical results. The 465 reports in the new Lift namespace include both requested theorems. `PrintSignatures.lean` produces the unedited `Signatures.txt` transcript of the principal types and definitions.

## Proof map

Import `MultiOrder`. Milestone B uses the namespace `MultiOrder.Lift`. The original five MultiOrder proof modules and the SemanticD4 sources are unchanged. Descriptions of conditional results inside those modules concern the earlier stage.

| Sources in MultiOrder | Role in the proof |
| --- | --- |
| Dual, Rank, Median, Transfer, Bridge | Milestone A connects M4's ordinary-CNF pseudo-reduction and random expansion to the dual degree drop, equality-mask ranks, simultaneous median cuts and polynomial transfer. The finite bridge yields the conditional placement bound. |
| Syntax, Layout, Physical | Literal and row semantics, slot injection, selector chains, private blocks, ordered distinct pairs, flag bodies and triggers. The indices retain multiplicity. |
| Sound, Pinning, Realization | Decode arbitrary satisfying assignments, including mixed blocks. Set unused slots to one. Use one private triple per gate and one slot per singleton. Evaluate all clauses and Boolean corrections. Relabel physical variables and rows by finite ordinals. |
| Virtual, Cells, Circuit | Index a cell by the base clause occurrence and two compatible local bit patterns. Compute disagreement by two OR chains with one-way port links. Distinct oriented pairs and the private outputs ensure that flag indexing is injective. |
| Construction | `virtual_and_physical_lift` proves the counts, width, soundness, pair injection and the exact pinning property. `Exact` quantifies over every two disjoint selections of the required sizes. Their order separation is used later in transfer. |
| Counts, Size | `size_bounds` proves the finite lower and upper estimates for M and the upper estimate for P. `convert_exponent` gives the physical-variable exponent. |
| Main | `empty_orders`, `all_lists`, `outcome_of_bound` and `main_multiorder_roabp_ips` instantiate the conditional bridge and take the probability limit. |

## Parameters and scope

Write N = 2bn, d = 3b, q for the cardinality of the indexed cell type, and T = floor(C log₂ N). The proof uses g = 2q(d−1), V = N+4g, u = N+2g, R = 5g+q, B = u·2^T, S = 3·2^T and L = BS. The definitions `countM` and `countP` implement the two exact counts.

* M = L + VL + V(L−1) + 4L(L−1).
* P = B·binom(S,3) + V·(binom(L,2)+3(L−1)+1) + 3gL(L−S+1) + binom(u,2)LS + (R+4)L(L−1).

For U = 2b + 4⌈α⌉·(2^(3b))²·(3b−1), the proof takes K₁ = 81 U² ((2b)^C)^4 and K₂ = 243 U³ ((2b)^C)^4. It gives n^(4C+2)/16 ≤ M ≤ K₁ n^(4C+2) and P ≤ K₂ n^(4C+3). The witness b comes from `random_placement_bound` using only α. The proof takes c = 1 and c′ = 1 / K₁^(1/(4C+2)).

* `Panel` draws signed triples independently with replacement. `chance` is normalized counting measure. Nonempty sample spaces are needed only eventually, for n ≥ 3. The finite lift takes n > 0 and b ≥ 1.
* The side-local map in `Exact` has one injection from cells into physical rows. Its image has precisely the prescribed masks. Every other row and every Boolean correction vanishes pointwise. The transfer theorem accepts arbitrary side-local data functions, including repeated dependence on a single bit. Exact mask agreement is proved for the particular constructed evaluation.
* `Program M w` uses width-w square polynomial matrices with constant endpoints selected by source and destination indices. This is the padded matrix convention. Variable-width layers can be embedded by zero padding to the maximum width, with no increase in that maximum. Conversion from a separate rectangular syntax is outside the formalization. An order gives positions, so its inverse is the reading list. A source index forces positive width.
* `Certificate.IsIPS` is an identity in `MvPolynomial (Fin M) (ZMod 2)`. All correction polynomials are unrestricted. An omitted coefficient is the empty sum and zero programs are allowed. Each occurrence contributes its own width, even when indices have identical clauses or programs cancel. Order lists may repeat elements. If T = 0, the only admissible list is empty and `empty_orders` proves that no certificate exists.
* The result concerns the lifted family and the shared order budget of Theorem 1. It leaves unrestricted orders per summand open.

## Source identities

| Input | SHA-256 |
| --- | --- |
| multiorder_ips_lean.zip | `720ebf404486c3e0f46e3942c1e1f7bd255f598e6ad7a20ddbcd3385671c0130` |
| MultiOrder_roABP_IPS_v1_2026-12-30.tex | `46705ecfdbb550bb636b048279335a78b00ccd8afee38b10f81ab9fce63a01b2` |
