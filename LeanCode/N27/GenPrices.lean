import Tammes.WideWRoot
import Tammes.WideColF
import N27.GenG0
import N27.GenG1
import N27.GenG2
import N27.GenG3

/-! # The colour prices of the search with 27 vertices (written by work/C/genw/mkw27.py) -/

noncomputable section
namespace N27
open Tammes Tammes.Wide Tammes.CertK

/-- the weights of the degrees 4, 5, 6, 7 -/
def gVl : List ℤ := [-165121708, -176651404, -193945947, -205887417]
abbrev gV : ℕ → ℤ := fun d => gVl.getD (d - 4) 0
theorem hV : ∀ i < 4, gV (4 + i) = -(qf VN i : ℤ) := by decide +kernel
theorem sy : symQ Q = true := by decide +kernel
/-- every map has 150 different darts with labels in `1 .. 27` -/
theorem good : goodHulls 27 HH nH 0 = true := goodHulls_add (i := 560) (j := 3709) (k := 0) g0 (goodHulls_add (i := 560) (j := 3149) (k := 560) g1 (goodHulls_add (i := 560) (j := 2589) (k := 1120) g2 (goodHulls_add (i := 560) (j := 2029) (k := 1680) g3 (goodHulls_add (i := 560) (j := 1469) (k := 2240) g4 (goodHulls_add (i := 560) (j := 909) (k := 2800) g5 (goodHulls_add (i := 560) (j := 349) (k := 3360) g6 g7))))))

end N27
end
