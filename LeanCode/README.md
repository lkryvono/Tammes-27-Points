# LeanCode

The Lean proof consists of two libraries. `Tammes` holds the parts that do not depend on the number
of points: 206 modules with 42,894 lines. `N27` is the proof for 27 points: 29 modules with 1,156
lines, which are described below, and 1,541 data modules of the certificates. The data modules are
stored in [Certificates](../Certificates), and [unpack.py](../unpack.py) writes them into the folder
`N27`. This folder is the source directory of both libraries: the module `N27.Main` is the file
[N27/Main.lean](N27/Main.lean). The proof ends in
[Showcase27_WithProofs.lean](../Showcase27_WithProofs.lean), which derives the theorem
`Tammes27.tammes_27_points` from `N27.tammes27`.

## The proof for 27 points

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem in terms of inner products (`N27.Tammes27`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `Base` | The cutoff `N27.c0`, the triangulation `N27.faces` of the convex hull of the best configuration and its edges. |
| `RefData`, `Ref` | The best configuration exists: an exact solution of the equations of the 52 contacts near the decimal table (`N27.exists_X`). (Section 12) |
| `More`, `Pair`, `Degrees` | There are no twenty-eight points at this distance (`N27.none28`). The degrees of the vertices of the hull: all are between 4 and 7, or exactly one vertex has degree 8 (`N27.degrees`). (Section 5) |
| `Clique` | Every cycle of three edges is a triangle of the hull (`N27.clique`). (Section 5) |
| `Stars` | The prices of the stars for the 23 classes of degrees that are searched (`N27.stars`), and the result that the other 82 classes do not occur (`N27.none`). (Section 6) |
| `GenMaps`, `GenMaps8` | Two lists of triangulations that contain everything the searches leave: 4,269 with degrees 4 to 7, the first of which is the hull of the best configuration, and 40 with a vertex of degree 8. (Sections 6 and 8) |
| `GenPrices`, `GenPrices8`, `GenCls8`, `GenAll`, `GenAll8`, `GenSearch`, `GenSearch8`, `Search` | The search over all triangulations: the hull of a configuration at this distance is one of the triangulations of the lists, up to reflection (`N27.search_geo` for the degrees 4 to 7, `N27.search8` for a vertex of degree 8). (Sections 6 and 8) |
| `CEasy`, `COut` | No triangulation of the first list except the first one belongs to a configuration at this distance (`N27.out`): 4,216 are excluded by one certificate each (`N27.easy`), 52 by trees of boxes. (Sections 7 and 9) |
| `Ends`, `Near` | A configuration with the first triangulation lies in the neighbourhood of the best configuration (`N27.near`). (Section 10) |
| `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other configuration (`N27.local_unique`). (Section 11) |
| `Main`, `Last`, `Final`, `Proof` | The assembly of the proof (`N27.tammes27`). |

The points have the numbers 0 to 26, as in the statement. *At this distance* means: with pairwise
inner products at most `N27.c0`, a rational number slightly above the largest inner product of the
best configuration; every configuration at least as good as the best one has this property. A
*class* is the list of the numbers of vertices of degree 4, 5, 6 and 7. The sections are those of
[analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).

## The library Tammes

| Topic | Modules | Number | Contents |
| --- | --- | ---: | --- |
| Definitions | `Model`, `LeastDistance`, `Lib` | 3 | Configurations with inner products at most $c$ (`Tammes.Sep`) and congruent configurations; the translation between inner products and angular distances. `Lib` lists the modules of Mathlib that the library imports. |
| Convex hull | `Geo…` | 11 | The convex hull of a configuration that admits no further point: its faces, cut into triangles, form a triangulation of the sphere (`Tammes.IsHull`, `Tammes.exists_hull`). The half angles of a spherical triangle and the sums of the angles at a vertex. |
| One triangle | `Face…` (without `FaceCol…`, `FaceStar…`) | 12 | The angle functions of one side of a spherical triangle, bounds of their second derivatives, and tables of bounds on a grid. A table that passes the checks bounds the functions for all triangles that occur (`Tammes.FaceK.Tab.cov`). |
| Basic inequality | `MainHull`, `MainGrid`, `MainRow`, `MainCol`, `FaceCol…` | 6 | The sum over all triangles of a hull with weights at the vertices and multipliers at the edges (`Tammes.Metric.basic`), and bounds for one triangle from the tables (`Tammes.Grid.Cov.grid`, `Tammes.sum_colours`). |
| Degrees | `Deg…`, `GeoClique…` | 12 | Conditions on weights which show that there is no configuration with one more point, that the degrees of the vertices are bounded (`Tammes.mark_hub`, `Tammes.no_pair`), and that every cycle of three edges is a triangle of the hull (`Tammes.IsHull.cliqueP`). |
| Prices of the stars | `Star…` | 13 | The star of a vertex consists of the triangles at this vertex. Lower bounds for the cost of one star, of the stars of two neighbours and of a star with the stars of all neighbours, in terms of the degrees; from them a price for every vertex, and the theorems that the prices exclude a class of degrees or bound its search (`Tammes.Star.slack`, `Tammes.Star.none`, `Tammes.Star.none_sing`). |
| Search over triangulations | `Gen…`, `Wide…`, `FaceStar…` | 81 | A checker that replays a stored search over all triangulations with given numbers of vertices of each degree, with its soundness theorem (`Tammes.WideW.runs_sound`; an earlier form is `Tammes.Gen.runs_sound`). `GenGate…` treats a vertex of degree 8 (`Tammes.Gate.gate_ok`). |
| Certificates for one triangulation | `Cert…`, `MainRun`, `MainTree`, `MainEnds`, `MainBlk…` | 29 | A certificate consists of integer weights and shows that a triangulation, or a box of edge lengths of a triangulation, does not occur (`Tammes.SOut.of_cert`, `Tammes.CertK.oneB_sound`, `Tammes.CertK.Blk.one_sound`). Chains and trees of boxes lead to a contradiction or to a neighbourhood of the best configuration (`Tammes.CertK.run_sound`, `Tammes.CertK.split_sound`, `Tammes.CertK.near_of_into`). |
| Local uniqueness | `Loc…` | 31 | Weighted angle sums at the vertices along a path between two configurations: in a neighbourhood of the best configuration there is no other one (`Tammes.Loc.K.Inst.unique`), and in a larger box the edge lengths are improved step by step (`Tammes.Loc.K.Frame.goes_fast`). |
| Existence | `Ref…` | 4 | The best configuration as an exact zero of a system of equations near its decimal approximation (`Tammes.RefK.Data.exists_ref`). |
| Assembly | `Main`, `MainCase`, `MainCases`, `MainDeg` | 4 | Optimality and uniqueness from the parts of the proof (`Tammes.Open.congruent`, `Tammes.OpenCase.end`). |

## Checkers and soundness theorems

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel
proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The files that define checkers import only the core of Lean, and most of
them have names that end with `K` or `Kernel`. The commands `packedF`, `pack_table`, `star_table`,
`star_rows` and similar ones write number literals and definitions, which the kernel checks like
every other term. No file uses `native_decide` or an additional axiom, and `sorry` occurs only in
[Showcase27.lean](../Showcase27.lean), which states the theorem without its proof.

## Names in the comments

Triangles of the hull are called tiles, triangulations are also called maps, and the best
configuration is called the reference. Some comments name programs and files in `work/…` and
`cert/…`, or a worker with a letter. They tell how a module was written. These programs and files
are not part of the repository, and nothing in the verification depends on them: the kernel checks
everything that the modules state.
