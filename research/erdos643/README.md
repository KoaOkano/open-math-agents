# Quadratic excess over the pair-shadow in Erdős 643

For every prime $q \ge 12$, there is a 3-uniform hypergraph on $12q$ vertices with $31q^2$ edges and exactly $30q^2$ pairs contained in edges. All unordered pairs of disjoint edges have different unions. The excess of the edge count over the pair-shadow is $q^2=n^2/144$. Consequently even an additive $o(n^2)$ correction to the proposed pair-shadow inequality fails along this family. The asymptotic bound in Erdős's original problem remains open for triples. [Left to Solve reduction](https://lefttosolve.com/p/Erdos643.erdos_643.parts.ii.R1.H1.R1.H1) · [Huang, Ma and Yang, §7](https://arxiv.org/html/2609.37744v1#S7)

## Construction

HBreitkreutz exhibited the finite seed and posted a Lean proof of the counterexample in site notes 151608 and 160458. Its edges are the triples inside `{0,1,3,4,5}`, `{1,2,6,7,8}` and `{0,2,9,10,11}`, together with `{0,1,2}`. It has 31 triples and 30 shadow pairs. [Original board and attribution](https://lefttosolve.com/api/desk/board?problem=Erdos643.erdos_643.parts.ii.R1.H1.R1.H1)

Embed the 12 base vertices at distinct field coordinates $x_i$ in $\mathbb{F}_q$. For every pair of field elements $a,b$, lift each seed triple to the graph of $x\mapsto ax+b$ in the vertex set $\{0,\ldots,11\}\times\mathbb{F}_q$. Any two vertices of a lifted edge determine its line. Each line therefore contributes all 31 edges and all 30 shadow pairs exactly once.

To check avoidance, consider two different partitions of the same six vertices into two triples. Draw their intersections as a two-by-two array. Its row and column sums are three. Since the partitions are different, two opposite entries have size two and the other two have size one. Call the singleton vertices $x,y$ and the doubletons $A,B$. Then $A\cup\{x\}$, $A\cup\{y\}$, $B\cup\{x\}$, $B\cup\{y\}$ would all be edges. The first two must lie on one line through the two points of $A$, and the last two on one line through $B$. Both lines contain $x,y$, so they coincide. Projection onto the base now gives the forbidden configuration in the seed.

## Lean verification

The three files use Lean 4.33.1 and `formal-conjectures` at `9097e2f90e66`. In an environment with that library built, put these files in the Lean search path and compile them in the listed order.

1. `ShadowPacking.lean` checks the seed, proves preservation of intersecting common links, and counts lifted tuples.
2. `ShadowUnions.lean` connects intersecting common links to the canonical `Finset.HasRepeatedDisjointUnion` predicate.
3. `AffineShadowFamily.lean` identifies the actual finset pair-shadow and proves `KoaOkano.ShadowPacking.prime_field_family`.
