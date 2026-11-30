import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.FullGeometrySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_absorb_varlen_fwd.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_varlen_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r15_value" : RegName), ("r28_value" : RegName)),
   (("r15_z" : RegName), ("r28_z" : RegName)),
   (("r16_value" : RegName), ("r15_value" : RegName)),
   (("r16_z" : RegName), ("r15_z" : RegName)),
   (("r17_value" : RegName), ("r16_value" : RegName)),
   (("r17_z" : RegName), ("r16_z" : RegName)),
   (("r18_value" : RegName), ("r17_value" : RegName)),
   (("r18_z" : RegName), ("r17_z" : RegName)),
   (("r19_value" : RegName), ("r18_value" : RegName)),
   (("r19_z" : RegName), ("r18_z" : RegName)),
   (("r20_value" : RegName), ("r19_value" : RegName)),
   (("r20_z" : RegName), ("r19_z" : RegName)),
   (("r21_value" : RegName), ("r20_value" : RegName)),
   (("r21_z" : RegName), ("r20_z" : RegName)),
   (("r22_value" : RegName), ("r21_value" : RegName)),
   (("r22_z" : RegName), ("r21_z" : RegName)),
   (("r23_value" : RegName), ("r22_value" : RegName)),
   (("r23_z" : RegName), ("r22_z" : RegName)),
   (("r24_value" : RegName), ("r23_value" : RegName)),
   (("r24_z" : RegName), ("r23_z" : RegName)),
   (("r25_value" : RegName), ("r24_value" : RegName)),
   (("r25_z" : RegName), ("r24_z" : RegName)),
   (("r26_value" : RegName), ("r25_value" : RegName)),
   (("r26_z" : RegName), ("r25_z" : RegName)),
   (("r27_value" : RegName), ("r26_value" : RegName)),
   (("r27_z" : RegName), ("r26_z" : RegName)),
   (("r28_value" : RegName), ("r27_value" : RegName)),
   (("r28_z" : RegName), ("r27_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  []

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vcat", "candidate_vcat_1", "candidate_vcos", "candidate_vdiv", "candidate_vindex", "candidate_vindex_1", "candidate_vmul_7", "candidate_vmul_8", "candidate_vpow_1", "candidate_vreciprocal", "candidate_vsin", "candidate_vto_copy_14", "candidate_vto_copy_15"]

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.FullGeometrySource
