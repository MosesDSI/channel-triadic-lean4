# Acknowledgments & Contributors

## Authorship

The discrete-first ontology, structural channel-multiplicity framing of integer
$k$, $S_3$ $\pm 21$ parity-volume structure on `[2, 1, 4]`, universal
$\Omega_m = \{1, \dots, 6m + 3\}$ tri-partition optimality conjecture (Open
Frontier #1), and zero-axiom / zero-`grep` 8-gate verification standard
formalized in this repository were authored and directed by **Jonathon Pearson**
(`MosesDSI`).

## Contributors

- **Jonathon Pearson (`MosesDSI`)** — Author & Principal Investigator: conceptual
  foundations, graph-channel multiplicity question, $S_3$ $\pm 21$ parity and
  $\Omega_m$ tri-partition architecture, and zero-axiom / zero-`grep` audit rules.
- **Google Gemini (via Antigravity)** — Formalization Contributor: Lean 4
  (`v4.33.1`, zero-Mathlib, zero-axiom, zero-transitive-`NatOps`, zero-`decide`)
  proof engineering across `ChannelGraph.lean` and `TriadicChannel21.lean`,
  subtraction-free `distNat` / `DZ` universal $\Omega_m$ optimality proof for
  all $m \in \mathbb{N}$, and the 8-gate zero-`grep` clean-room audit harness
  (`verify_all.ps1`, `verify_all.sh`, `AuditChannelTriadic.lean`,
  `AuditClosure.lean`, `RefereeCheck.lean`, CI).

## Verification Scope

No claim relies on trust in an AI or in prose. Every constant across all 3
modules and its full transitive `Init` closure (`598` constants across `4` core
`Init` modules) is verified directly by the Lean 4 `v4.33.1` kernel (`--trust=0`)
with empty axiom footprint (`[]`) and zero transitive `NatOps`.
