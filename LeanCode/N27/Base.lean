import Tammes.MainHull
import Tammes.RefCase
import N27.Statement

/-! # 27 points: the constants that all parts use

The number `c0`, the triangulation of the hull of the reference (positively oriented, in the numbering of the table) and its edges. Written by
work/d/n27/base.py from the table of N27/Statement.lean. -/

namespace N27
open Tammes

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 758390 / 1000000

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num
theorem c_le_c0 {c : ℝ} (h : c ≤ 758389210776678 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

/-- the 50 triangles of the hull of the reference -/
def faces : List (Triple 27) := [(0, 3, 15), (0, 15, 16), (0, 16, 20), (0, 20, 26), (0, 26, 3), (1, 3, 26), (1, 9, 24), (1, 17, 9), (1, 19, 3), (1, 24, 19),
  (1, 26, 17), (2, 4, 10), (2, 5, 8), (2, 7, 5), (2, 8, 4), (2, 10, 13), (2, 13, 7), (3, 19, 23), (3, 23, 15), (4, 8, 15),
  (4, 15, 23), (4, 23, 25), (4, 25, 10), (5, 6, 12), (5, 7, 6), (5, 12, 16), (5, 16, 8), (6, 7, 21), (6, 11, 14), (6, 14, 12),
  (6, 21, 11), (7, 13, 21), (8, 16, 15), (9, 11, 22), (9, 17, 11), (9, 22, 24), (10, 18, 13), (10, 25, 18), (11, 17, 14), (11, 21, 22),
  (12, 14, 20), (12, 20, 16), (13, 18, 22), (13, 22, 21), (14, 17, 20), (17, 26, 20), (18, 24, 22), (18, 25, 24), (19, 24, 25), (19, 25, 23)]

/-- its 75 edges -/
def edges : List (Fin 27 × Fin 27) := [(0, 3), (0, 15), (0, 16), (0, 20), (0, 26), (1, 3), (1, 9), (1, 17), (1, 19), (1, 24), (1, 26), (2, 4), (2, 5), (2, 7), (2, 8), (2, 10), (2, 13), (3, 15),
  (3, 19), (3, 23), (3, 26), (4, 8), (4, 10), (4, 15), (4, 23), (4, 25), (5, 6), (5, 7), (5, 8), (5, 12), (5, 16), (6, 7), (6, 11), (6, 12), (6, 14), (6, 21),
  (7, 13), (7, 21), (8, 15), (8, 16), (9, 11), (9, 17), (9, 22), (9, 24), (10, 13), (10, 18), (10, 25), (11, 14), (11, 17), (11, 21), (11, 22), (12, 14), (12, 16), (12, 20),
  (13, 18), (13, 21), (13, 22), (14, 17), (14, 20), (15, 16), (15, 23), (16, 20), (17, 20), (17, 26), (18, 22), (18, 24), (18, 25), (19, 23), (19, 24), (19, 25), (20, 26), (21, 22),
  (22, 24), (23, 25), (24, 25)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 27) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

end N27
