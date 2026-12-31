# B(24) = 36

> Draft result, December 2026. Not peer reviewed.

A message starts at one vertex of a graph. In each round, every vertex informed at the start of the round can pass it to one uninformed neighbour. No vertex takes part in two calls in the same round. The broadcast function B(n) is the smallest number of edges in a simple n-vertex graph where every vertex can reach all the others in ⌈log₂ n⌉ rounds. For n = 24, that is five rounds.

The published bounds we know of are 35 ≤ B(24) ≤ 36 [1, 2]. We give a computer-assisted proof that **B(24) = 36**.

## Lower bound: 35 edges are not enough

Suppose a 35-edge graph works. Every vertex must have degree at least 2, since a degree-1 source reaches at most 1 + 16 = 17 vertices.

Let k be the number of degree-2 vertices and H the set of vertices of degree 4 or more. Let h = |H| and q be the sum of (deg v − 4) over H. Counting degrees gives k = h + q + 2.

- **A degree-2 source has at most one vertex to spare.** It reaches at most 1 + 16 + 8 = 25 vertices. If one neighbour has degree 2 it reaches at most 1 + 16 + 5 = 22, and with neighbours of degrees 3 and 4 it reaches at most 1 + 15 + 7 = 23. So either both neighbours are in H, or one has degree 3 and the other has degree at least 5.
- **The second possibility must occur.** Suppose all degree-2 vertices have both neighbours in H. A degree-2 source reaches at most 1 + 8 + 4 = 13 vertices by round 4. So round 5 needs at least 11 calls, leaving at most two vertices unmatched. This gives k − 2 ≤ h, so q = 0. But now both neighbours have degree 4. The source reaches at most 1 + 15 + 8 = 24 vertices, so its first callee must use all three remaining edges in rounds 2, 3 and 4. This leaves the source and its first callee unmatched in round 5. Every other degree-2 vertex needs its own neighbour in H, giving k − 1 ≤ h, a contradiction.

So some degree-2 vertex has a neighbour of degree 3. It must call its other neighbour first, and reaches at most 1 + 16 + 7 = 24 vertices. A degree-2 vertex with two degree-4 neighbours also has no slack.

This leaves three cases. Take the first row that applies, using the case names in the proof files.

| Case | Degrees of the source’s neighbours | Most vertices reached | SAT formulas |
|---|---|---|---:|
| A | 3 and d ≥ 6, with d as large as possible | 1 + 16 + 7 = 24 | 1 |
| P | 4 and 4 | 1 + 15 + 8 = 24 | 18 + 1 |
| Q | 3 and 5 | 1 + 16 + 7 = 24 | 13 + 1 |

In each case both callees must reach their full totals. The same holds for their callees, and so on. This fixes the whole tree of calls up to relabelling. The tree accounts for 23 of the 35 edges, leaving just 12 to choose.

For each choice the graph must still work from all 24 sources. The SAT search found no such graph. CaDiCaL 1.7.3 reported all 34 formulas unsatisfiable and `cake_lpr` verified the LRAT proofs, according to [the run log](proof/certified.log).

Adding edges cannot destroy the broadcast property, so it is enough to rule out exactly 35 edges.

<details>
<summary>How the 34 formulas are obtained and checked</summary>

We can move each call to the first idle round of its caller after the caller was informed, if there is one before the call. The callee was still uninformed then, and all later calls remain valid. So we can assume each vertex makes its calls in consecutive rounds as soon as it can.

A non-source vertex of degree d with t rounds left can make at most m = min(d − 1, t) calls. Its subtree therefore has at most

$$
1 + 2^{t-1} + \cdots + 2^{t-m} = 1 + 2^t - 2^{t-m}
$$

vertices, counting the vertex itself. This gives the totals above. The generator also uses two further bounds.

- A vertex with only degree-2 neighbours reaches at most 1 + 9 + 5 + 3 + 2 + 1 = 21 vertices.
- A degree-3 vertex with two degree-2 neighbours needs its third neighbour in H. Otherwise it reaches at most 1 + 13 + 5 + 3 = 22.

In P and Q the forced trees give three more conditions.

- When one neighbour has degree 3 and the other has degree at least 5, the first callee must start subtrees of sizes 8 and 4. So it has a neighbour in H and at least two neighbours of degree 3 or more. The second callee must start a subtree of size 4, so it has a neighbour of degree 3 or more.
- With two degree-4 neighbours the same argument applies in the order they are called.
- Let t count the degree-3 vertices with a degree-2 neighbour. In a broadcast from a degree-2 source with a degree-3 neighbour, only the source and its degree-3 neighbour are unmatched in round 5. So k − 1 ≤ h + t − 1, giving t ≥ q + 2.

The generator fixes the tree, chooses exactly 12 more edges and imposes the degree and case conditions. For each source it requires five rounds of disjoint calls along edges from informed to uninformed vertices. Only the callees are added to the informed set each round. If $z_r$ informed vertices make no call in round r, the search also uses

$$
\sum_{r=1}^5 2^{5-r}z_r = 32 - 24 = 8.
$$

In P and Q each listed profile specifies the number of vertices of each degree from 4 upwards. The extra formula in each row covers all profiles omitted from the list. So any graph that works can be relabelled along its tree to satisfy one of the 34 formulas.

The log records the formula hashes and verification results. The LRAT files (about 43 GB in all) were not retained. To regenerate them, start with a fresh copy of the proof directory, with `cadical` on your PATH and an executable `cake_lpr`.

```sh
cd proof
mv certified.log certified.previous.log
python3 certify.py --cake /path/to/cake_lpr --workers 4
```

The runner skips jobs already marked verified, hence the change of log name. Check that all 34 jobs report `VERIFIED UNSAT` and that the formula hashes agree with the old log. Add `--keep` to retain the proofs. The original solve and check times totalled about 3.1 hours. Allow about 4 GB of RAM and up to 7.1 GB of temporary proof data per worker.

</details>

## Upper bound: a graph with 36 edges

Label the vertices A to X and take the following 36 edges.

```
AB AC AE BM BP BQ CD CI CV DJ DN EO
FH FP FW GI GQ GR GS HS JS KM KR LM
LS MO MT NT NW OS OU OX PU RW VW WX
```

`python3 check.py` replays a five-round schedule from each of the 24 sources (552 calls in total). The checker uses only the Python standard library. The graph and schedules can also be checked independently in [the JSON certificate](cert_24_36.json), where A to X are numbered 0 to 23.

## References

1. G. Barsky, H. Grigoryan, H. A. Harutyunyan, *Tight lower bounds on broadcast function for n = 24 and 25*, Discrete Applied Mathematics 175 (2014), 109–114. [doi](https://doi.org/10.1016/j.dam.2014.05.018)
2. J.-C. Bermond, P. Hell, A. L. Liestman, J. G. Peters, *Sparse broadcast graphs*, Discrete Applied Mathematics 36 (1992), 97–130. [doi](https://doi.org/10.1016/0166-218X(92)90226-Z)

