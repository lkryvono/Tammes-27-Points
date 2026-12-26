# The Tammes problem for 27 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Tammes problem for $N=27$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 27 points have a best configuration, that this configuration is unique up to orthogonal
transformations and relabelling of the points, and where it lies: its coordinates are given up to
$10^{-11}$, its least distance is the angle $40.6776006851\ldots^\circ$, and the 52 pairs of
points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 27 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 27 equal caps that do not overlap: their angular
diameter is then $40.6776006851\ldots^\circ$. Two of the caps touch each other exactly when their
centres are one of the 52 pairs. In the best configuration six caps touch five others, eleven
touch four, and ten touch three. The arcs that join the centres of touching caps divide the sphere
into 4 triangles and 23 quadrilaterals. This last statement is not part of the theorem; it follows
from the table and the list of the pairs below.

![The best configuration of 27 points on the unit sphere, rotating: 27 equal caps around the points, and 52 arcs that join the centres of caps that touch.](Visualization/tammes-27-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{26})$ of 27 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 26}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,26$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

Let $X^0=(x^0_0,\ldots,x^0_{26})$ be the following 27 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,26$.

```math
X^0=\left(\begin{array}{rrr}
-0.426919776584 & -0.240129374458 & -0.871824172574\\
0.408909060008 & -0.885069541786 & -0.222362961946\\
-0.575331990915 & 0.646386368110 & 0.501176379483\\
-0.384770011919 & -0.799491553320 & -0.461264884961\\
-0.926919140471 & -0.022262868980 & 0.374600149083\\
-0.342452264908 & 0.923422002917 & -0.173257758235\\
0.490114932937 & 0.859624238021 & -0.144338220575\\
0.056476530815 & 0.916521427603 & 0.395978375940\\
-0.871948931242 & 0.478289381593 & -0.104615145947\\
0.870897144483 & -0.480474829012 & 0.103354256888\\
-0.463181315759 & 0.076402270251 & 0.882964190572\\
0.980560231687 & 0.195614166307 & -0.015386031815\\
0.079184650870 & 0.721605278855 & -0.687761304956\\
0.132647407905 & 0.434377934197 & 0.890909914334\\
0.686459556091 & 0.387534787356 & -0.615296730400\\
-0.911293956928 & -0.158807239566 & -0.379899440283\\
-0.549543882873 & 0.426665837016 & -0.718302014699\\
0.771733876446 & -0.300187696149 & -0.560637290079\\
0.144093589461 & -0.257668221248 & 0.955428765129\\
-0.156691074756 & -0.972522161831 & 0.172187548444\\
0.170780152616 & 0.097772438248 & -0.980446168737\\
0.664684462713 & 0.581937664968 & 0.468554286204\\
0.747680505679 & -0.081421468500 & 0.659048105903\\
-0.762453878897 & -0.639283498466 & 0.099903409075\\
0.394358618848 & -0.749116402145 & 0.532264873703\\
-0.408080184974 & -0.590844573797 & 0.695969289729\\
0.178843027557 & -0.573368037824 & -0.799540033204
\end{array}\right)
```

Let $K$ be the set of the following 52 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,3),\ (0,15),\ (0,16),\ (0,20),\ (0,26),\ (1,9),\ (1,19),\ (1,26),\ (2,7),\\
(2,8),\ (2,10),\ (3,19),\ (3,23),\ (3,26),\ (4,8),\ (4,10),\ (4,23),\ (5,7),\\
(5,8),\ (5,12),\ (6,7),\ (6,12),\ (6,14),\ (6,21),\ (7,13),\ (8,15),\ (8,16),\\
(9,11),\ (9,17),\ (9,22),\ (9,24),\ (10,13),\ (10,25),\ (11,14),\ (11,21),\ (12,16),\\
(12,20),\ (13,18),\ (13,21),\ (14,17),\ (14,20),\ (15,23),\ (17,26),\ (18,22),\ (18,24),\\
(18,25),\ (19,23),\ (19,24),\ (19,25),\ (20,26),\ (21,22),\ (23,25).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{26})$ of 27 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 27 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to $X$.
2. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,26$ and $k=0,1,2$.
3. The least distance satisfies $40.6776006851^\circ\lt d(X)\lt40.6776006852^\circ$ and
   $|\cos d(X)-0.758389210776577|\le1.1\cdot10^{-13}$.
4. For $0\le i\lt j\le26$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. So
the theorem describes all of them: after a relabelling every best configuration is the image of
$X$ under an orthogonal transformation, and the same 52 pairs of its points touch each other.

`tammes_27_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase27.lean](Showcase27.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 52 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem tammes_27_points :
    ∃ X : Fin 27 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      40.6776006851 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 40.6776006852 ∧
      |Real.cos (leastDistance X) - 0.758389210776577| ≤ 1.1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 27 → Point` has the members `Y 0`, …, `Y 26`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 27)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 27 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 27 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 27 → Point) (i j : Fin 27) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 27 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 27)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 27 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `tammes_27_points` in
[Showcase27_WithProofs.lean](Showcase27_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.758390$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 27 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to $X$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the points. An interval
  form of Newton's method shows that they have a solution near the table $X^0$. This solution is
  the configuration $X$; it has the properties 2 to 4.
* **No further point.** There are no 28 points on the sphere with distances of at least $d_0$. So
  every point of the sphere has a distance of less than $d_0$ from a point of $Y$, and the circle
  through the corners of a face of the convex hull of $Y$ has an angular radius of less than
  $d_0$. The convex hull, with its faces cut into triangles where necessary, is a triangulation of
  the sphere with 27 vertices, 75 edges and 50 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that there are no 28 points with distances of at least $d_0$, and
  it leaves two kinds of triangulations: every vertex has between four and seven neighbours; or
  one vertex has eight and all others have between four and seven.
* **Closed paths of three edges.** Three vertices that are joined to each other by edges are
  always the corners of one of the triangles. If this is wrong, one considers three such vertices
  for which the angles between the three edges have the smallest possible sum. Then at each of
  them at least three triangles lie between the two edges, and the angle between these edges is
  larger than a right angle. All edges are shorter than $90^\circ$. So by the law of cosines each
  of the three edges is longer than the other two, which is impossible.
* **The costs of the triangles.** The proof assigns a cost to every triangle. The costs are not
  negative, and their sum over all triangles is the same number for all configurations. The
  inequality, applied to a part of the triangulation, gives lower bounds for the cost of all
  triangles at one vertex, at two neighbouring vertices, and at a vertex and all its neighbours.
  These bounds depend only on the numbers of neighbours of the vertices. For example, the
  triangles at a vertex with seven neighbours need more than a quarter of the whole cost. A second
  cost is made for triangulations with many vertices that have four or seven neighbours. The
  numbers of the vertices with four, five, six and seven neighbours satisfy two linear equations,
  which have 105 solutions. Combinations of the bounds show that 82 of the solutions do not occur.
* **The search.** For each of the other 23 solutions a search builds the triangulations triangle
  by triangle. The bounds give every vertex a price, which depends on the numbers of neighbours of
  the vertex and of its neighbours, and a partial triangulation whose prices exceed a budget is
  not continued. The finished triangulations are tested once more, with prices for the single
  triangles that depend on the numbers of neighbours of six vertices, the corners of the triangle
  and the vertices opposite to its sides. The inequality remains true if these numbers are
  replaced by any other numbers between four and seven, and most of the finished triangulations
  are excluded by such a replacement. Lean does not trust the program that found the steps of the
  search: the kernel repeats all 76,487,843 steps. Every triangulation that it leaves is in a list
  of 4,269 triangulations, one of which is that of $X$.
* **A vertex with eight neighbours.** For the second kind of triangulations further inequalities,
  whose weights also distinguish this vertex, its neighbours and the other vertices, leave 372
  possibilities for the numbers of neighbours. The search for these possibilities has 3,074,020
  steps and leaves 40 triangulations. For each of them one inequality with weights made for the
  triangulation shows that no configuration has it.
* **The other triangulations.** For 4,233 triangulations of the first list one inequality with
  weights made for the triangulation shows that no configuration has it. For the 35 others besides
  that of $X$ several inequalities and case distinctions shorten the possible intervals for the
  lengths of the edges step by step until nothing is left. Together these are 11,843 inequalities;
  two triangulations need 5,032 and 4,866 of them. By a numerical computation one of these two
  belongs to a configuration whose least distance is only $0.09^\circ$ smaller than that of $X$.
* **The triangulation of $X$.** This triangulation has 20 symmetries, but $X$ has only four. So
  there are five different solutions for the lengths of its edges that all belong to
  configurations congruent to $X$, and they lie close together. Between them lies a configuration
  with a fivefold symmetry; by a numerical computation its least distance is only $0.00002^\circ$
  smaller than that of $X$. If $Y$ has this triangulation, then 35,392 inequalities and 178 case
  distinctions on the length of an edge show that the inner products of $Y$ at the 75 edges lie in
  one of four boxes, that is, in one of four lists of intervals. In a box the angles at the
  vertices, which add up to $2\pi$, and bounds for their derivatives restrict the inner products
  at the edges further. Three of the boxes turn out to be impossible. In the fourth one, after a
  relabelling of the points, the inner products of $Y$ at the edges differ from those of $X$ by at
  most $203/500000$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Twenty-four
  combinations of these equations are linear relations between the differences of the inner
  products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the relations force
  all differences to be zero. So $X$ and $Y$ have the same lengths of the edges, and $Y$ is
  congruent to $X$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase27.lean](Showcase27.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase27_WithProofs.lean](Showcase27_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N27/Statement.lean](LeanCode/N27/Statement.lean): the theorem in the form of the
  library, `N27.Tammes27`, with inner products in place of distances.
  [LeanCode/Tammes/LeastDistance.lean](LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N27/Proof.lean](LeanCode/N27/Proof.lean): the end of the proof, `N27.tammes27`.
- [LeanCode/N27/Ref.lean](LeanCode/N27/Ref.lean): the existence of the configuration $X$,
  `N27.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [LeanCode/Tammes/Ref.lean](LeanCode/Tammes/Ref.lean).
- [LeanCode/Tammes/GeoMain.lean](LeanCode/Tammes/GeoMain.lean): the convex hull as a
  triangulation, `Tammes.exists_hull`.
- [LeanCode/Tammes/MainHull.lean](LeanCode/Tammes/MainHull.lean): the inequality for a
  triangulation, `Tammes.Shows.basic`.
  [LeanCode/Tammes/FaceCov.lean](LeanCode/Tammes/FaceCov.lean): the tables bound the functions of
  a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N27/More.lean](LeanCode/N27/More.lean): no 28 points (`N27.none28`).
  [LeanCode/N27/Degrees.lean](LeanCode/N27/Degrees.lean): the two kinds of triangulations
  (`N27.degrees`).
- [LeanCode/Tammes/GeoCliqueP.lean](LeanCode/Tammes/GeoCliqueP.lean): three vertices that are
  joined to each other are the corners of a triangle, `Tammes.IsHull.cliqueP`.
  [LeanCode/N27/Clique.lean](LeanCode/N27/Clique.lean): this theorem for 27 points, `N27.clique`.
- [LeanCode/Tammes/StarPatch.lean](LeanCode/Tammes/StarPatch.lean): the lower bounds for the costs
  of the triangles at one vertex, at two neighbouring vertices, and at a vertex and its
  neighbours, `Tammes.Star.Hyp.L_ge`, `Tammes.Star.Hyp.D_ge` and `Tammes.Star.Hyp.R_ge`.
  [LeanCode/Tammes/StarSum.lean](LeanCode/Tammes/StarSum.lean): the combination of the bounds for
  all vertices (`Tammes.Star.sum_Ev`). [LeanCode/N27/Stars.lean](LeanCode/N27/Stars.lean): the
  prices of the vertices for the 23 solutions that are searched (`N27.stars`), and the 82
  solutions that do not occur (`N27.none`).
- [LeanCode/Tammes/WideWRun.lean](LeanCode/Tammes/WideWRun.lean): the search is sound.
  [LeanCode/N27/GenSearch.lean](LeanCode/N27/GenSearch.lean) and
  [LeanCode/N27/GenSearch8.lean](LeanCode/N27/GenSearch8.lean): its results for the two kinds,
  `N27.search_geo` and `N27.search8`. The data of the searches are in the modules `GenC…` and
  `GenE…`.
- [LeanCode/Tammes/Cert.lean](LeanCode/Tammes/Cert.lean): a triangulation is excluded by one
  inequality (`Tammes.SOut.of_cert`).
  [LeanCode/Tammes/MainRun.lean](LeanCode/Tammes/MainRun.lean): the steps that shorten the
  intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [LeanCode/Tammes/CertSplit.lean](LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [LeanCode/Tammes/LocQuick.lean](LeanCode/Tammes/LocQuick.lean):
  the restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_quick7`).
- [LeanCode/N27/COut.lean](LeanCode/N27/COut.lean): the other triangulations are excluded
  (`N27.out`). [LeanCode/N27/Near.lean](LeanCode/N27/Near.lean): the triangulation of $X$ leads to
  the neighbourhood of $X$ (`N27.near`).
- [LeanCode/N27/Loc.lean](LeanCode/N27/Loc.lean): uniqueness in this neighbourhood,
  `N27.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique` in
  [LeanCode/Tammes/LocUnique.lean](LeanCode/Tammes/LocUnique.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase27.lean](Showcase27.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase27_WithProofs.lean](Showcase27_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code: the library `Tammes` with the definitions, the checkers and the theorems that do not depend on the number of points (206 modules), and the 29 readable modules of the proof for 27 points. |
| [Certificates](Certificates) | The data of the certificates: 1,541 further Lean modules in 8 compressed archives, for the tables of the functions of a side, the numbers of neighbours, the costs of the triangles, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. |
| [unpack.py](unpack.py) | Writes the data of the certificates into `LeanCode/N27` and compares all modules with their SHA-256 values. |
| [Visualization](Visualization) | The animation above, an SVG file of 413 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the data of the certificates and to compile
both showcase files with everything that they import, run

```sh
python3 unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase27.lean` produces one expected `sorry` warning. `unpack.py` compares all modules with the
SHA-256 values of [Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3
only. `LEAN_NUM_THREADS` is the number of modules that are compiled at a time.

A complete build on Linux compiles the 1,778 modules of this repository on top of Mathlib in 15.6
hours of CPU time, in 64 minutes on 30 to 45 processors, and no module needs more than 9.0 GB of
memory. The program `leanchecker` of Lean has sent the compiled modules through the kernel once
more, in 15.1 hours of CPU time, and accepted all of them. These figures were measured on a
computer cluster that ran other jobs.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `27` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. The largest difference is the way to the triangulations. The reference proof
excludes most of its 118,597 patterns of the numbers of neighbours, and a program for the
generation of graphs lists all 169,087,536 triangulations that belong to the others. Here the
prices of the vertices exclude parts of a triangulation while it is being built, and no list of
all triangulations is needed. The separate search for the largest term of every triangle is
replaced by tables that are common to all triangles, and the steps in the neighbourhood of the
best configuration, with a Taylor expansion at the end, by comparisons of the angle sums. All
weights are new.
