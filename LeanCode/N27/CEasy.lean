import Tammes.CertHull
import Tammes.CertCover
import Tammes.MainGrid
import N27.Base
import N27.CT16
import N27.PT32
import N27.C16_0
import N27.C16_1
import N27.C16_2
import N27.C16_3
import N27.C16_4
import N27.C16_5
import N27.C16_6
import N27.C16_7
import N27.C16_8
import N27.C16_9
import N27.C16_10
import N27.C16_11
import N27.C16_12
import N27.C16_13
import N27.C16_14
import N27.C16_15
import N27.C16_16
import N27.C16_17
import N27.C16_18
import N27.C16_19
import N27.C16_20
import N27.C16_21
import N27.C16_22
import N27.C16_23
import N27.C16_24
import N27.C16_25
import N27.C32_0
import N27.C32_1
import N27.C32_2

/-! # 4216 triangulations of the list are excluded by one certificate each (worker D, written by work/d/n27/case27.py) -/

set_option maxRecDepth 100000
noncomputable section
namespace N27
open Tammes Tammes.CertK Tammes.Gen

theorem gr16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem gr32 : Grid c0 33 T32.rows := T32.cov.grid (by norm_num)

/-- the maps that need several certificates or a finer table -/
def hard : List ℕ := [1417, 1420, 1733, 1978, 1994, 2087, 2123, 2204, 2207, 2463, 2488, 3255, 3730, 3731, 3750, 3751, 3755, 3768, 3769, 3792, 3793, 3803, 3818, 3858, 3886, 3888, 3889, 3891, 3911, 3918, 3920, 3921, 4131, 4132, 4179, 4181, 4182, 4201, 4216, 4225, 4226, 4227, 4237, 4238, 4239, 4241, 4242, 4243, 4244, 4246, 4256, 4268]
theorem all_in : Nat.beq (bits (hard ++ (C16_0.L.map Prod.fst ++ (C16_1.L.map Prod.fst ++ (C16_2.L.map Prod.fst ++ (C16_3.L.map Prod.fst ++ (C16_4.L.map Prod.fst ++ (C16_5.L.map Prod.fst ++ (C16_6.L.map Prod.fst ++ (C16_7.L.map Prod.fst ++ (C16_8.L.map Prod.fst ++ (C16_9.L.map Prod.fst ++ (C16_10.L.map Prod.fst ++ (C16_11.L.map Prod.fst ++ (C16_12.L.map Prod.fst ++ (C16_13.L.map Prod.fst ++ (C16_14.L.map Prod.fst ++ (C16_15.L.map Prod.fst ++ (C16_16.L.map Prod.fst ++ (C16_17.L.map Prod.fst ++ (C16_18.L.map Prod.fst ++ (C16_19.L.map Prod.fst ++ (C16_20.L.map Prod.fst ++ (C16_21.L.map Prod.fst ++ (C16_22.L.map Prod.fst ++ (C16_23.L.map Prod.fst ++ (C16_24.L.map Prod.fst ++ (C16_25.L.map Prod.fst ++ (C32_0.L.map Prod.fst ++ (C32_1.L.map Prod.fst ++ (C32_2.L.map Prod.fst))))))))))))))))))))))))))))))) (Nat.shiftLeft (Nat.sub (Nat.pow 2 4268) 1) 1) = true := by decide +kernel

theorem easy {k : ℕ} (h0 : 0 < k) (h1 : k < 4269) (h : k ∉ hard) : SOut c0 (mapOf 27 (hullAt (24 * fc 27) HH k)) := by
  have use16 : ∀ {L}, allH CT16.T 27 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 27 (hullAt (24 * fc 27) HH k)) := fun {L} a m => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    exact allH_sound c0_lt_one gr16 CT16.small CT16.ok a p hp
  have use32 : ∀ {L}, allH PT32.T 27 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 27 (hullAt (24 * fc 27) HH k)) := fun {L} a m => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    exact allH_sound c0_lt_one gr32 PT32.tabs.sl PT32.tabs.t a p hp
  have c := cover all_in h0 h1
  rw [List.mem_append] at c
  replace c := c.resolve_left h
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_0.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_1.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_2.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_3.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_4.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_5.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_6.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_7.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_8.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_9.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_10.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_11.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_12.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_13.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_14.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_15.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_16.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_17.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_18.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_19.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_20.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_21.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_22.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_23.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_24.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_25.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use32 C32_0.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use32 C32_1.acc c
  exact use32 C32_2.acc c

end N27
end
#print axioms N27.easy
