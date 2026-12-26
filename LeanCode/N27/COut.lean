import N27.CEasy
import N27.GenMaps
import N27.KG0
import N27.KG1
import N27.KE4242
import N27.KE4243
import N27.KE4268

/-! # All triangulations of `N27.left` are excluded (worker D, written by work/d/n27/case27.py)

4216 by one certificate each (N27/CEasy.lean), 52 by trees of boxes with certificates (N27/KG<i>.lean, N27/KE<k>.lean). -/

set_option maxRecDepth 100000
noncomputable section
namespace N27
open Tammes Tammes.CertK Tammes.Gen

theorem hard_out : ∀ k ∈ hard, SOut c0 (mapOf 27 (hullAt (24 * fc 27) HH k)) := by
  unfold hard
  simp only [List.forall_mem_cons]
  exact ⟨out1417, out1420, out1733, out1978, out1994, out2087, out2123, out2204, out2207, out2463, out2488, out3255, out3730, out3731, out3750, out3751, out3755, out3768, out3769, out3792, out3793, out3803, out3818, out3858, out3886, out3888, out3889, out3891, out3911, out3918, out3920, out3921, out4131, out4132, out4179, out4181, out4182, out4201, out4216, out4225, out4226, out4227, out4237, out4238, out4239, out4241, out4242, out4243, out4244, out4246, out4256, out4268, fun _ h => absurd h List.not_mem_nil⟩

theorem out : ∀ l ∈ left, SOut c0 l := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := mem_mapsFrom.mp hl
  by_cases h : 1 + i ∈ hard
  · exact hard_out _ h
  · exact easy (by omega) (by omega) h

end N27
end
#print axioms N27.out
