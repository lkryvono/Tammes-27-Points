import N27.Ends
import N27.KB0

/-! # 27 points: the neighbourhood of the reference (worker D)

The tree of boxes `into0` (written by work/d/n27/blk/gen27.py from X3's tree) ends in four boxes, these are the boxes of N27/Ends.lean. -/

namespace N27
open Tammes Tammes.CertK

theorem faces0 : triples 27 K0.F = faces := by decide +kernel
theorem near : ∀ c : ℝ, c ≤ 758389210776678 / 10 ^ 15 → SNear c0 c edges faces prod (203 / 500000) :=
  near_of K0.root (faces0 ▸ into0) (by decide +kernel)

end N27
#print axioms N27.near
