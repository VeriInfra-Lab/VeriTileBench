import bench.bug_detection.tasks.attention__sq16.Proofs.FP.SourceGraph
import bench.bug_detection.tasks.attention__scale3.IO

namespace VeriTile.Bench.BugDetection.attention__scale3
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.FiniteMaskAttention
noncomputable section
open scoped VeriTile.Spec
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

namespace SourceProof
theorem original_instance : Kernels.original=VeriTile.Triton.FP.FiniteMaskAttention.fixedSource 62 Bool.false := by rfl
theorem candidate_instance : Kernels.candidate=VeriTile.Triton.FP.FiniteMaskAttention.fixedSource 62 Bool.true := by rfl
theorem public_io {α : Type} : IO.FP.io α=VeriTile.Triton.FP.FiniteMaskAttention.io 64 α := by rfl
theorem public_admissible {α : Type} :
    @IO.FP.admissible α=@VeriTile.Triton.FP.FiniteMaskAttention.admissible α 64 := by rfl
end SourceProof

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean SourceProof.public_admissible
end
end VeriTile.Bench.BugDetection.attention__scale3
