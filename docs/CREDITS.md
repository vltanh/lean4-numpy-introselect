# Credits and provenance

The-Anh Vu-Le maintains [lean4-numpy-introselect](https://github.com/formal-audit/lean4-numpy-introselect). The repository history records the [manuscript](https://github.com/formal-audit/lean4-numpy-introselect/commit/2aca390), the [rotation proofs](https://github.com/formal-audit/lean4-numpy-introselect/commit/7619577), the [median and fallback arguments](https://github.com/formal-audit/lean4-numpy-introselect/commit/8b4e13d) and the [experiment harness](https://github.com/formal-audit/lean4-numpy-introselect/commit/9f0d967).

The generic selection extracts carry the NumPy Developers' [1.24.2](../experiments/LICENSE-numpy-1.24.2.txt) and [2.3.5](../experiments/LICENSE-numpy-2.3.5.txt) BSD license notices. Each header identifies its versioned source and Git blob. The [prior-work review](prior-work.md) lists independent formalizations consulted for context.

## Integration and review on 21 December 2026

The local integration session began at 08:15 Pacific time. Codex CLI 0.178.0 with GPT-6 used the [formalize-math-paper workflow, version 4.8.1](https://github.com/vltanh/formalize-math-paper/tree/768ec76957ee8cfbec4ca0b2c12983c9b8889a9c), Lean 4.37.1, Std, Python, NumPy 2.3.5, C++17 and pdfLaTeX. The axiom audit follows the workflow's full-import strategy.

The work covered module boundaries, the explicit certified-offset count, closed trace formulas, independent comparison statements and the manuscript and data checks. A separate GPT-6 review compared the proofs and Challenge with the mathematical arguments, checked the NumPy source and examined the literature on rotated inputs and formal selection. Review was automated. Total development time, token usage and expenditure were not tracked across the project.
