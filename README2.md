# Multi-Order $\mathbb{F}_2$-roABP $\mathrm{IPS}_{\mathrm{LIN}}$ Lower Bounds for Width-3 CNFs (Lean 4.37.1)

[![Multi-Order IPS CI](https://github.com/Vanibal93/multiorder-ips-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Vanibal93/multiorder-ips-lean/actions/runs/52782196770)

Lean 4.37.1 / Mathlib 4.37.1 formalization accompanying the working manuscript *Multi-Order $\mathbb{F}_2$-roABP $\mathrm{IPS}_{\mathrm{LIN}}$ Lower Bounds for Width-3 Selector Lifts of Random 3-CNFs* (`v1`, Dec. 30, 2026), building on the expansion pseudo-reduction formalized in [`Vanibal93/semantic-d4-lean-m4`](https://github.com/Vanibal93/semantic-d4-lean-m4) and the equality-lifting / `roABP-IPS_LIN` framework of Hakoniemi, Limaye, and Tzameret (*FOCS 2026*, `arXiv:2605.04544`).

> **Status:** Working research artifact. Milestones A and B pass hosted GitHub Actions CI with zero `sorry`s and only standard Lean axioms. External human peer review, global priority verification, and unrestricted independent orders per summand remain open.

## Hosted CI Verification

Verified on commit [`36fa44c2407511dd3984c955175b290636d2318c`](https://github.com/Vanibal93/multiorder-ips-lean/commit/36fa44c2407511dd3984c955175b290636d2318c) (all **55** files from `multiorder_ips_lean_b.zip` committed unchanged; this `README.md` was added afterward as documentation):

- **Actions Run #1:** [Run `52782196770`](https://github.com/Vanibal93/multiorder-ips-lean/actions/runs/52782196770) — **SUCCESS** (`4,557` build jobs, `0` errors; one GitHub runner deprecation warning on `actions/checkout@v4`)
- **Durations:** Job setup `1.77s` · Checkout `0.98s` · Lean setup `39.73s` · Mathlib cache `61.43s` · Lean build `61.39s` · Axiom verification `2.32s` · Cleanup `0.29s` · Total `2m 48s`
- **Hosted axiom check:** Empty diff against `Axioms.txt` (exit code `0`) across all **1,415** audited project declarations (including **102** new named Milestone B lemmas and theorems). Every audited declaration uses a subset of `[propext, Classical.choice, Quot.sound]`, and both `virtual_and_physical_lift` and `main_multiorder_roabp_ips` depend on all three.
- **Signature transcript check:** `Signatures.txt` diff passed locally (empty, exit code `0`); this check is omitted from the hosted workflow.

## Principal Theorem Signatures

```lean
MultiOrder.Lift.virtual_and_physical_lift {n m b : ℕ} (v : Base n m b) (T : ℕ) (hn : 0 < n) :
  Fintype.card v.Gate = v.g ∧
    Fintype.card (Node v.Single v.Gate) = v.V ∧
      Fintype.card (v.Single ⊕ v.Gate) = v.units ∧
        Fintype.card (Edge v.Gate v.Cell) = v.R ∧
          Fintype.card (v.PV T) = v.M T ∧
            Fintype.card (v.PI T) = v.P T ∧
              Width3 (v.cnf T hn) ∧
                (Unsat v.F → Refuted (v.cnf T hn)) ∧
                  (∀ (p : Node v.Single v.Gate → Slots v.units T), Legal p → Function.Injective (first p v.net.wire)) ∧
                    Exact (v.slot T) (v.cnf T hn) v.mask ∧ Realizes (Letter b) v.F (v.slot T) (clausePoly ∘ v.cnf T hn)

MultiOrder.Lift.main_multiorder_roabp_ips (C α : ℝ) (hC : 0 < C) (hα : Real.log 2 / Real.log (8 / 7) < α) :
  ∃ (b : ℕ),
    1 ≤ b ∧
      ∃ (c : ℝ) (k₁ : ℝ) (k₂ : ℝ) (c' : ℝ),
        0 < c ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < c' ∧
          Filter.Tendsto
            (fun (n : ℕ) => chance fun (z : Panel n ⌊α * ↑n⌋₊ 3) => Outcome (formula z) C b c k₁ k₂ c')
            Filter.atTop (nhds 1)

def MultiOrder.Lift.Outcome : {n m : ℕ} → CNF n m → ℝ → ℕ → ℝ → ℝ → ℝ → ℝ → Prop :=
fun {n m : ℕ} (F : CNF n m) (C : ℝ) (b : ℕ) (c k₁ k₂ c' : ℝ) =>
  Unsat F ∧
    ∃ (v : Base n m b) (hn : 0 < n),
      v.F = F ∧
        have T : ℕ := budget C b n;
        let M : ℕ := v.M T;
        let P : ℕ := v.P T;
        have f : Fin (v.P T) → Row (Fin (v.M T)) := v.cnf T hn;
        Width3 f ∧ Refuted f ∧
          ↑n ^ (4 * C + 2) / 16 ≤ ↑M ∧
            ↑M ≤ k₁ * ↑n ^ (4 * C + 2) ∧
              ↑P ≤ k₂ * ↑n ^ (4 * C + 3) ∧
                ∀ (orders : List (Order M)),
                  orders.length ≤ T →
                    ∀ (p : Certificate M (Fin P)),
                      p.Uses orders.toFinset →
                        p.IsIPS (clausePoly ∘ f) →
                          2 ^ (c' * ↑M ^ (1 / (4 * C + 2))) ≤ 2 ^ (c * ↑n) ∧ 2 ^ (c * ↑n) ≤ ↑p.total
```

## Formalization Scope & Caveats

- **roABP representation:** Modeled using square, zero-padded polynomial matrices; no separate Lean conversion theorem from rectangular syntax is included.
- **IPS model:** Formal `MvPolynomial (Fin M) (ZMod 2)` identities with unrestricted Boolean-axiom correction polynomials; empty coefficient sums, cancelling terms, repeated clause indices, and repeated orders (`orders.toFinset`) are permitted, and `empty_orders` covers `T = 0`.
- **Quantifier binding:** The width-3 lift `f := v.cnf T hn` is fixed prior to quantifying over order lists and `IPS_LIN` certificates, with no residual `Realizes` assumption.
- **Outside scope:** Unrestricted independent variable orders per roABP summand remain open.

## Reproduce Locally

With Lean `4.37.1` installed via `elan`:

```bash
mapfile -t modules < <(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' $(find . -maxdepth 2 -name '*.lean') | sort -u)
lake exe cache get "${modules[@]}"
lake build
lake env lean CheckAxioms.lean | tee actual-axioms.txt
diff -u Axioms.txt actual-axioms.txt
```

## Companion Artifacts & Checksums

| File | SHA-256 |
| --- | --- |
| `multiorder_ips_lean_b.zip` (55 files, verified commit) | `d4f680a643c48c6bf047635195deb7f922354f1e417e55bded9ede6217c4a3e3` |
| `MultiOrder_roABP_IPS_v1_2026-12-30.pdf` (9 pp.) | `202ec809324ca27949897c7eed8898472da9224f11867c6e43bc36494d5622a3` |
| `MultiOrder_roABP_IPS_v1_2026-12-30.tex` | `46705ecfdbb550bb636b048279335a78b00ccd8afee38b10f81ab9fce63a01b2` |
| `multiorder_ips_sanity.py` | `5713a48e77c510414d2c21a4695040755a7cb86e4ff54a339ee965cef33dd647` |
