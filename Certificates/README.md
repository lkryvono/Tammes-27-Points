# Certificates

The computational part of the proof: exact data on which the Lean kernel evaluates the checkers of
[LeanCode](../LeanCode). This folder holds the data, 1,541 Lean modules in 8 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16, 32 and 64 levels (files `T…`), and the same numbers in the packed forms that the certificates use (files `CT…`, `PT…`, `BT…`, `LB…`) (Section 4) | 26 | 0.3 | `N27.T64.cov`, `N27.PT64.tabs` |
| [Degrees](Degrees.tar.xz) | Prices of the triangles for the degrees of their vertices and of the opposite vertices (`Opp`), and the possible neighbourhoods of a vertex of degree 8 (files `Hub8`, `Gate8…`) (Sections 5 and 8) | 5 | 0.01 | `N27.Opp.prices`, `N27.words8` |
| [VertexStars](VertexStars.tar.xz) | Bounds for the cost of single stars, pairs of adjacent stars and stars with the stars of the neighbours, for all possible degrees (files `Star/F…` and `Star/G…` for two costs), and the check of the prices for the 23 searched classes and for 17 classes that the prices exclude (files `Star/C…`) (Section 6) | 202 | 1.1 | `N27.stars`, `N27.none` |
| [Triangulations-1](Triangulations-1.tar.xz), [Triangulations-2](Triangulations-2.tar.xz), [Triangulations-3](Triangulations-3.tar.xz) | The stored search in the 23 classes of degrees. Every triangulation that it leaves is in a list of 4,269 triangulations with degrees 4 to 7 (4,263 of them occur) or in a list of 40 with a vertex of degree 8 (Sections 6 and 8) | 1,197 | 76.0 | `N27.search_geo`, `N27.search8` |
| [Exclusion](Exclusion.tar.xz) | The certificates for the triangulations of the lists. In the first list 4,216 are excluded by one certificate each and 52 by trees of boxes; those of the second list are excluded by one certificate each. For the first triangulation, that of the best configuration, the boxes lead to the neighbourhood of the configuration (Sections 7 and 9) | 105 | 28.9 | `N27.out`, `N27.outE`, `N27.into0` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate (`LocData`), and the last four boxes: three are empty and one lies in the neighbourhood (files `Lr…`) (Sections 10 and 11) | 6 | 0.08 | `N27.local_unique`, `N27.near` |

The third column gives the number of modules, the fourth the size of the archives. The modules have
160.2 MB in unpacked form. The theorems are in the modules of the archives or in the modules of
[LeanCode/N27](../LeanCode/N27) that import them.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an
alphabet of 64 characters (`packedF "…"`), definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on
the data. Almost all of these modules were written by programs. Their headers often name the
program; the programs are not part of this repository, and nothing in the verification depends on
them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N27](../LeanCode/N27). From the root of
the repository:

```sh
python3 unpack.py
```

This writes the modules and then compares every Lean module below `LeanCode` with
[MANIFEST.sha256](MANIFEST.sha256). The manifest lists the SHA-256 of the 1,776 modules of both
libraries, of a data module in its unpacked form. `python3 unpack.py --check` only compares the
modules, and `python3 unpack.py --clean` removes the unpacked modules again.
