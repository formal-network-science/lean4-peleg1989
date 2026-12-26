# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.358, in the VS Code extension, in one session. The model of the main session and of the
  sub-agents was Claude Opus 5.6 (`claude-opus-5-6`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.3, with the
  conventions of the collection. The choices that they leave open were made without questions to the maintainer: every
  result that the paper cites in a proof is proved, "NP-complete" and "polynomial time" are theorems about Turing
  machines, and a claim that fails as printed is stated in the closest correct form.
- Review: no person has reviewed the proofs. Sub-agents other than the writers, all Claude Opus 5.6, checked the
  statements against the scan, compared the proofs with the paper's arguments, and checked the report, with its findings
  and its account of the literature, against the scan and the sources.

## First formalization (2026-12-26)

How it was made:

- The main session read the scan of the paper, which has no TeX source, wrote the inventory of its claims and of the
  results that it cites, the definitions, the statements and the Challenge. A sub-agent compared the statements with the
  scan while the first proofs were written, and its proposals were applied.
- Sub-agents wrote the proofs in parallel, by parts of the paper: the basic lemmas and the lower bounds for directed
  graphs; the partitions and Theorem 2.4; graphs of large girth; hypercubes and the classes of graphs with sparse
  spanners; planar graphs; the theory of chordal graphs; star spanners, split graphs and the 3-spanner; clique trees and
  the 5-spanner. Others wrote the reductions and the algorithms on Turing machines: the edge dominating set problem, the
  reduction of Theorem 2.2, the membership in NP, the directed problem, the algorithms of Section 2 and that of Theorem
  3.18.
- The main session compared each part with the paper when it came in. Two sub-agents then compared the proofs with the
  paper's, one those of Sections 2 and 4, the other those of Section 3. They found no mathematical error, and departures
  that were not reported yet.
- The main session added the bridge to the chordal graphs of CSLib Frontier and the form of Lemma 4.1 with the printed
  bound, ran the audit of the axioms, the route check and Comparator, and wrote the report, the README and the metadata
  of the submission.
- A sub-agent searched the literature. Two others checked the report and the README: one the findings, the readings and
  the departures against the scan and the Lean code, the other the account of the literature, the simpler proofs and the
  open directions against the sources. The second found the asymptotic value of the least number of edges of the
  3-spanners of hypercubes in the literature, and the better bounds for Lemma 4.1 of the report's Section 11.

Figures, from the start (2026-12-26 08:23 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-26 10:04
PST):

- Elapsed time: 1.7 h.
- Sub-agents: 21, at most 16 at once, with 3.7 h of work in all.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session | 343 | 0.52 M | 2.30 M | 42 M |
| Sub-agents | 973 | 1.28 M | 4.96 M | 79 M |

- Model calls: Claude Opus 5.6, 192 by the main session and 538 by sub-agents.

The figures come from the transcript of the session (`session_stats.py` of the skill) and cover all of its work,
including some that is not in this repository. They leave out what came after that commit: these credits and the last
checks.
