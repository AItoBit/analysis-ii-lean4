# Quokka submissions

Each chapter has a draft Entry Editor JSON file for one open target. The names
use the chapter numbering of the 2006 edition. The entries are original
working paraphrases and need to be checked against the source before submission;
the files have been validated as JSON. Remote submission and compatibility with
a specific Quokka cluster have yet to be verified.

In [Quokka](https://quokka.reaslab.io), use **Entry Editor → Load JSON** for the
chapter file, then **Check entries**. Select a cluster with a Lean/Mathlib version
compatible with this repository, turn on **Need Proof**, and submit. Review the
returned Lean signatures against the source, then build and check the returned
proofs before merging. Treat each chapter file as its own job.

See the [Quokka operations guide](https://docs.reaslab.io/guides/quokka-operations.html)
and the [M2F project description](https://github.com/optsuite/M2F) for the
statement compilation and proof repair stages.
