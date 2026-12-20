# A finite counterexample to Farr's conditional inequality

[The main theorem](Farr.lean) is `Farr.counterexample`. It proves that the two singleton
events have strictly positive conditional correlation for the graph and colour sets
defined in this project. It also proves that the vertex set is nonempty, the three
sets of colours are pairwise disjoint and the conditioning event has positive probability.

## Rebuild

Use Lean 4.33.1 via the included `lean-toolchain` and keep the supplied
`lake-manifest.json`. Mathlib is pinned to
`0df444a360eaa60ab8c11dca51a86af692955474`. In a clean copy of this directory,
with Elan installed and access to the dependencies, run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Farr
lake env lean Audit.lean
```

The cache command downloads compiled dependency files and may be omitted if they
are already available. The checksum command uses GNU coreutils and checks the
supplied source bytes. [Audit.lean](Audit.lean) prints the definitions, theorem types
and axiom dependencies. The only expected axioms are `propext`, `Classical.choice`
and `Quot.sound`.

## How the finite model matches the question

[Basic.lean](Farr/Basic.lean) defines a vertex as a part paired with an index in
that part. The 80 signed parts have weight 1,000,000 each, the three A selectors
have weight 210 each and the five B selectors have weight 200 each.
Each part has 1,000,000,000 times its weight in vertices, giving a total of
80,001,630,000,000,000 vertices. Any bijection from this finite type to a numbered vertex set gives the same
experiment.

There are 1,000,000 colours, numbered from zero. A painting is a function from
vertices to colours. Its law is uniform counting on the finite set of all such
functions. [Count.lean](Farr/Count.lean) proves `prob_product` for arbitrary
allowed colour sets at each vertex. Thus each vertex independently chooses
each colour with probability 1/1,000,000. This is the endpoint $p=1/n$,
so the unused symbol has probability zero. The event `good graph D` requires
that no edge be monochromatic in any colour in $D$. For the three sets
$I=\{3\}$, $J=\{4\}$ and $K=\{0,1,2\}$, the final inequality is

$$
\Pr(A_I\mid A_K)\Pr(A_J\mid A_K)
  < \Pr(A_I\cap A_J\mid A_K).
$$

## Proof map

* [Graph.lean](Farr/Graph.lean) defines the simple graph and proves the exact
  cover by boxes. A plan specifies either one selector and its prescribed signs
  or no selector and one freely chosen sign per coordinate. A box allows
  each colour to occupy any subset of those parts, including the empty set.
  [Count.lean](Farr/Count.lean) proves the exact box probability `prob_box`.
* [Energy.lean](Farr/Energy.lean) decomposes the quadratic approximation to
  the scaled loss. Its excess over $40000000 k+1420 k+10 k^2$ is the
  squared norm of the sign sum divided by four plus the selector penalties.
  [Gram.lean](Farr/Gram.lean) checks the integer inner products and a small
  pair-score inequality by kernel reduction. The excess is 30 and 60 for
  the three-A and five-B witnesses. It is at least 56 for any four selectors.
  A missing selector incurs a penalty of 210.
* [Estimate.lean](Farr/Estimate.lean) bounds the scaled loss for each part
  between its approximation and that approximation plus $1/200$.
  [Loss.lean](Farr/Loss.lean) sums these errors over 88 parts. For a plan with
  approximate cost $T$, its box probability lies between
  $\exp(-1000(T+0.44))$ and $\exp(-1000T)$.
* [Events.lean](Farr/Events.lean) proves the finite union bound and
  $(8+2^{40})^4\le 2^{164}\le\exp(164)$. [Farr.lean](Farr.lean) uses one
  witness for each lower bound and the union bound for each four-colour
  upper bound. The approximate costs are 120004380 and 200007410 for the
  witnesses and at least 160005896 for four colours. After both error
  allowances and both covering factors, the lower exponent exceeds the
  upper exponent by $1000(2-2\cdot0.44)-2\cdot164=792$.
  The theorem `reverse_product` gives the strict comparison before division.
  The final theorem divides by the positive conditioning probability.
