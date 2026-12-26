import Tammes.DegSat
import N27.T32
import N27.Base

/-! # 27 points: no 28 points, all degrees between 4 and 8

Written by work/E/mkcase2.py from the integers of worker X4 (cert/work/x4/n27/pre.json). -/

namespace N27
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- weights for "no 28 points" -/
def sat : SatQ := ⟨-60, -64, 5, 0, -4423027, -4717899, 4545159, 1953801⟩
/-- a vertex of degree 3 -/
def low : TagData := .of [-69, -123, -119, -128] [-3464219, -9054610, -8770376, -9435410] [[0, 0], [0, 21, 2, 7], [0, 0, 0, 5], [0, 0, 0, 10]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (-13) (670369)
/-- a vertex of degree at least 9 -/
def high : TagData := .of [-128, -95, -92, -99] [-9091434, -6977657, -6780458, -7293728] [[0, 13], [0, 3, 2, 5], [0, 0, 0, 4], [0, 0, 0, 8]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -110551), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36840),
  ((-1000, 0, 0, 242), (-1000, 0, 0, 0), (0, 0, 0, 0), -4073906)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) (sat.rows ++ (low.rows ++ (high.rows1 ++ geoRows))) = true := by decide +kernel
theorem holds : ∀ r ∈ sat.rows ++ (low.rows ++ (high.rows1 ++ geoRows)), Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

/-- **`T(28) < d₀`** -/
theorem none28 : ∀ X : Fin 28 → V, ¬ Sep c0 X :=
  sat.none c0_nonneg c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (by decide +kernel)

variable {T : Atlas 27} {Y : Fin 27 → V} {R g : Fin 27 → Fin 27 → ℝ}

theorem four_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 27) : 4 ≤ (T.nbr v).card :=
  four_le_of_data low (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 9054610) (mU := 3679350) (m := 3905275)
    (by norm_num) (by decide +kernel) H s v

theorem le_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 27) : (T.nbr v).card ≤ 8 :=
  Nat.lt_succ_iff.mp (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
    (lam := 6977657) (mU := 2747328) (m := 2996655) (k0 := 9) (by decide +kernel) H s v)

theorem geo_ok : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))

end N27
