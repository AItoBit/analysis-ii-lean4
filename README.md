# Analysis II in Lean 4

An independent Lean companion to Terence Tao, *Analysis II*, Hindustan Book
Agency, 2006. It uses the chapter and section numbering of that edition and
Mathlib's conventions for metric spaces, Fourier analysis and integration.
The repository contains Lean code, original working notes and references.

| Chapter | Topic | Pages | Lean module |
| --- | --- | --- | --- |
| 12 | Metric spaces | 389–419 | [Chapter12](AnalysisII/Chapter12.lean) |
| 13 | Continuity on metric spaces | 420–439 | [Chapter13](AnalysisII/Chapter13.lean) |
| 14 | Uniform convergence | 440–473 | [Chapter14](AnalysisII/Chapter14.lean) |
| 15 | Power series | 474–509 | [Chapter15](AnalysisII/Chapter15.lean) |
| 16 | Fourier series | 510–532 | [Chapter16](AnalysisII/Chapter16.lean) |
| 17 | Multivariable differentiation | 533–572 | [Chapter17](AnalysisII/Chapter17.lean) |
| 18 | Lebesgue measure | 573–601 | [Chapter18](AnalysisII/Chapter18.lean) |
| 19 | Lebesgue integration | 602–630 | [Chapter19](AnalysisII/Chapter19.lean) |

## Scope

All eight chapters have initial theorem selections. Full coverage of numbered
results, definitions and exercises is open. The chapter references mark the
topic of each Lean result. Some Lean results use a standard equivalent
presentation, a special case, or different hypotheses. In particular Chapter 16
uses a circle with normalized Haar measure, Chapter 17 includes the strict
Fréchet derivative form of the inverse function theorem, and Chapter 19 uses
Mathlib's general measure spaces.

[Coverage by section](COVERAGE.md) records the current declarations.
[Quokka inputs](quokka/) contain one scoped draft job per chapter.

## Build

Install Lean via [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get
lake build
```

The version and dependency revisions are pinned in `lean-toolchain` and
`lake-manifest.json`. Lake treats warnings as errors for the project library.
