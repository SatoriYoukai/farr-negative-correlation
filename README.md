# A counterexample to Farr's conditional negative correlation conjecture

Siyuan Li

The [paper](main.pdf) and its [LaTeX source](main.tex) give a finite
counterexample to [Conjecture 18 of Kahn and Neiman](https://arxiv.org/pdf/1001.0610v1#page=17).
Colour each vertex independently and uniformly from $10^6$ colours.
Condition on colours 1, 2 and 3 having independent classes. The events
that colour 4 and colour 5 have independent classes are then strictly
positively correlated.

## Construction

The graph is a blow-up of an 88-vertex graph. At each of 40 coordinates
a pair of parts encodes a sign. Eight more parts correspond to eight
sign vectors and form a clique in the base graph. An independent colour
class can use at most one of those eight parts. If it does, that part
determines the allowed sign at every coordinate.

Let $f_k$ denote the probability that $k$ specified classes are independent.
A product bound on the allowed colours at each vertex gives
$f_3 f_5 > f_4^2$. The comparison for four colours reduces to
a table with five cases in Section 4 of the paper.
The paper proves the inequality for every integer blow-up multiplier
$M\ge 10^9$. No search code or numerical approximation is needed.

## Verification

The [Lean project](lean/README.md) formalizes the instance $M=10^9$.
It uses the uniform measure on the finite set of all vertex colourings.
The theorem is `Farr.counterexample` in [Farr.lean](lean/Farr.lean).

With GNU Coreutils, pdfLaTeX with the AMS packages, geometry and hyperref,
Elan, Git and network access, run

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Farr
lake env lean Audit.lean
~~~

A fresh PDF may have different metadata. The [audit](lean/Audit.lean)
prints the definitions, theorem type and axiom dependencies.

## Disclosure

Siyuan Li set the research goals and acceptance criteria.
OpenAI Codex with GPT models developed all proofs, wrote the manuscript
and the Lean code, and conducted the internal reviews.
There has been no independent human verification.
