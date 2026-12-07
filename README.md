# MO510489 · Crosscut decomposition of simply connected planar domains

This is a Lean 4 formalization of the proposition registered for
[MathOverflow 510489](https://mathoverflow.net/questions/510489).
The proof is by [@yizhizhangxiu](https://github.com/yizhizhangxiu), with AI assistance
from GPT-6.2 and DeepSeek V4.1-Flash.

The final theorem is [`OMA.S_mo_510489.main`](OMAStatements/S_mo_510489.lean).
It proves that a universal real constant \(C\ge 1\) works for all nonempty
simply connected planar open sets. The chosen crosscuts are countable,
have endpoints on the original boundary, and have pairwise disjoint interiors.
The remainder is open. Any two points in one path component of the remainder
can be joined there by paths of length at most \(C\) times their Euclidean
distance plus any prescribed positive error.

The proposition and its definitions agree with the
[Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/2877af2a30614f2319e4d38aeab579558c9f2164/statements/mo-510489.lean).
The definitions are in [`S_mo_510489Defs.lean`](OMAStatements/S_mo_510489Defs.lean)
so that the proof modules can import them before the final theorem is declared.

## Proof structure

The argument constructs uniformly controlled disk models for the components
of polygonal domains cut along a medial-axis stopping tree. The root and
nonroot components are assembled in
[`BishopFinalAssembly.lean`](Mo510489/BishopFinalAssembly.lean).
The exhaustion and compactness argument transfers the estimates and cuts
to general simply connected open sets. The geometric construction is based
on [Christopher J. Bishop, *Tree-like decompositions of simply connected domains* (2012)](https://ems.press/content/serial-article-files/38374).

## Reproduce

Use Elan with Lean **4.33.1**. The toolchain file and Lake manifest pin the
Lean and Mathlib versions.

```sh
lake exe cache get
lake build
lake env lean verification/Round11MainAudit.lean
```

An independent source rebuild compiled all 294 reachable modules and passed 47
axiom checks with the pinned toolchain. The [audit result](verification/result.json)
and [source hashes](verification/module-sha256.txt) identify the checked source.
Both audited theorems report exactly
`propext`, `Classical.choice`, and `Quot.sound`.

## Single-file proof

[`standalone/MO510489.lean`](standalone/MO510489.lean) includes the proof and all
its local dependencies. Only the pinned Mathlib imports remain. Lean 4.33.1
compiled the full file and reported the same three axioms for both final
theorems. See [its audit and SHA-256](verification/single-file.json).

After fetching the Mathlib cache, check it with:

```sh
lake env lean -j4 standalone/MO510489.lean
```

## Dependencies and attribution

The vendored modules in `Schoenflies/` come from
[alonamaloh/schoenflies-lean at `05a43d2`](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237).
The [third-party directory](third_party/schoenflies-lean/) records the
upstream license, revision, and local Lean/Mathlib compatibility patch.
The Mathlib commit is `0df444a360eaa60ab8c11dca51a86af692955474`.
