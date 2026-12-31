# Engineering Notes — Volume 6 (`channel-triadic-lean4`, Stage 1)

Live build & verification log for `D:\ContinuumBridge\VerifyChannelTriadic` -> `MosesDSI/channel-triadic-lean4`, implementing Stage 1 of the bottom-up zero-axiom channel & observer verification roadmap.

---

## 1. Architectural Goal & Dependency Position

Following Volume 5 (`mediator-exchange-lean4`, Stage 0: slide-rule `HalfLogBand 2` + Mediator Defect $\delta(n, m)$ + 8D `Q_30_33_7` generating prime `7`), Stage 1 answers what an integer $k$ structurally means as a discrete communication channel and closes **Open Frontier #1** (universal tri-partition optimality on $\Omega_m = \{1, \dots, 6m + 3\}$ for all $m \in \mathbb{N}$) at `0` axioms:

- **Minimal dependency footprint:** Unlike Volumes 1–5 (which required `QRat`/`QQuad`/`MultiQuad`), Stage 1 runs directly on pure `Nat`, `List Nat`, and subtraction-free `DZ` from `ChannelTriadic.Core`. Result: only **3 target modules** (`467` constants, `598` transitive closure across just `4` core `Init` modules: `Init.Core`, `Init.Data.Nat.Basic`, `Init.Prelude`, `Init.SizeOf`), compiling from scratch in seconds.
- **Zero `grep` mandate:** All verification assertions in `verify_all.ps1` and `verify_all.sh` use exact PowerShell array membership or isolated Python (`python -I`) exact line/count checks (`check_line`, `check_substr_count`).

---

## 2. Key Zero-Axiom Proof Engineering Techniques

1. **Zero-`Finset` Pigeonhole Cut-Resistance (`ChannelGraph.lean`):**
   - Modeled relay paths directly as `List Nat` with custom `natEqBool`/`inListBool` (all 4 `Bool` / `Nat` constructor branches explicitly enumerated — zero overlapping wildcards, preventing `_sparseCasesOn` `propext` leakage).
   - `cut_hit_at_most_one` splits on `inListBool v p`: if `true`, `PairwiseDisjoint` guarantees `v` appears in no tail path so `rest` survives untouched with `ps.length = rest.length + 1`; if `false`, `p` is retained and recursion reduces `rest`.
   - `cut_resistance_of_disjoint_paths` follows immediately from `cut_surviving_paths`: if `ps' = []`, `ps.length <= 0 + cut.length` contradicts `NatLt cut.length ps.length`.

2. **Subtraction-Free Universal $\Omega_m$ Optimality (`TriadicChannel21.lean` — Open Frontier #1):**
   - Defined `distNat : Nat -> Nat -> Nat` by joint successor peeling (`distNat (x+1) (y+1) = distNat x y`) with zero `Nat.sub` and zero overlapping wildcards.
   - Replaced `p / 3` and `p % 3` with an exact additive witness theorem `omega_decompose`: every `1 <= p <= 6*m + 3` satisfies `q + t = 2*m` and `p = 3*q + r` (`r ∈ {1, 2, 3}`).
   - Proved exact `Nat` closed forms `classSum_le_identity` and `classSum_gt_identity` without ever subtracting:
     - Clever shortcut in `sumLower_gt`: at step `q + 1`, rewriting `3*(q + 1) + r = 3*q + ((r + d) + e)` (for `d + e = 3`) reduced the entire lower sum directly to `sumLower_le` in 3 lines without duplicating shift induction!
   - Shifted the three class sums by the shared base `B = 3*tri q + 3*tri t` inside `DZ` (`dz_triVariance_shift`), exposing exact closed-form variance polynomials:
     - `r = 2` ($C_2$): $V = 6\Delta^2 + 2$ (`dz_var_r2`, with $\Delta = q - t$), uniquely hitting $V = 2$ at $q = t = m$ ($p^* = 3m + 2$) and $V \ge 8 \ge 6$ whenever $p \neq 3m + 2$.
     - `r = 1, 3` ($C_1, C_3$): $V = 6w^2$ (`dz_var_arith_prog`), where $q + t = 2m$ forces $w = (t + 1) - q$ or $(q + 1) - t$ to be **odd**, hence $w \neq 0$ (`dz_odd_ne_zero_of_even_sum`), hence $w^2 \ge 1$ (`dz_sq_ge_one`), hence $V \ge 6$ universally!

---

## 3. Build Catches & Fixes (Live Engineering Record)

1. **`ChannelGraph.lean:125` (`nomatch` precedence inside `⟨...⟩`):**
   - `⟨[], PairwiseDisjoint.nil, fun _ h => nomatch h, ⟨1, rfl⟩⟩` parsed `, ⟨1, rfl⟩` as a second discriminant of `nomatch`.
   - **Fix:** Parenthesized `(fun _ h => nomatch h)` (and `(fun _ _ hcut => nomatch hcut)` on line 164). Compiled immediately in `1.8s` with 0 warnings.
2. **`TriadicChannel21.lean` first compile pass (28 mechanical fixes -> 1-line cleanup):**
   - `DZ.neg_add` and `DZ.ofNat_add` in `Core.lean` return propositional equality `=` rather than setoid `DZ.eq`. Added 3-line lift helpers `dz_eq_of_eq`, `dz_neg_add_eq`, `dz_ofNat_add_eq`.
   - `rw [← hde]` inside `sumTail_le` and `sumLower_gt` rewrote all literal `3`s (including `3 * q` and `3 * t`) instead of just `+ 3`. Targeted the single `+ 3` via `have h3 : 3 * q + 3 = 3 * q + (d + e) := congrArg (fun x => 3 * q + x) hde.symm`.
   - `DZ.eq (DZ.sub (DZ.ofNat a) (DZ.ofNat b)) DZ.zero` unfolded to `a = 0 + (0 + b)` (since `a + 0` reduces definitionally on `Nat`), factored cleanly into `nat_eq_of_dz_sub_zero`.
   - Simplified `hP1` / `hP2` in `det3DZ_swap12` and `hsq1` / `hsq2` in `dz_var_r2` to 2-step `add_assoc`/`add_comm` chains.
   - Rebuilt cleanly in `2.8s` with 0 errors and 0 warnings.
3. **First-try Zero-Axiom & Zero-`NatOps` Pass:**
   - Pre-flight `AuditChannelTriadic.lean`, `AuditClosure.lean`, `zero_axiom_hygiene.py`, `zero_axiom_natops.py`, and `--trust=0 RefereeCheck.lean` all passed on the very first run (`467` target / `598` transitive consts, `0` axioms, `0` transitive `NatOps`, `0` lexical hits, `21/21` referee theorems).
4. **Full Clean-Room 8-Gate Pass (`.\verify_all.ps1`):**
   - Fresh `.lake` deletion + `lake build -v` (`5/5` jobs, UTC `2026-12-31T21:24:39Z`) through Gate 8 (`2026-12-31T21:29:03Z`, total `4m26s`) exited `0` with all 8 gates green and raw unfiltered logs sealed in `out/01_build.txt` through `out/08_transitive_closure.txt`.
