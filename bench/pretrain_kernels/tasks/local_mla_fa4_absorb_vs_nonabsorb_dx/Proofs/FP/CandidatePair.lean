import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part0
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part72
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part144
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part216
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part288
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part360
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part432
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part504
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part576
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part648
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part720
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part792
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part864
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Part936

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.CandidatePair

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)

noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 24000000

private theorem adjacent (body : List ComputeStmt) (start front last : Nat) :
    slice body start front ++ slice body (start + front) last = slice body start (front + last) := by
  rw [slice, slice, slice, List.take_add, List.drop_drop]

private theorem join_adjacent (start front last : Nat)
    (a : ProgramCorrespondence names (slice donorBody start front) (slice targetBody start front))
    (b : ProgramCorrespondence names (slice donorBody (start+front) last) (slice targetBody (start+front) last)) :
    ProgramCorrespondence names (slice donorBody start (front+last)) (slice targetBody start (front+last)) :=
  adjacent donorBody start front last ▸ adjacent targetBody start front last ▸ join a b

private theorem bound_adjacent (M : Algebra Word) (start front last : Nat)
    (a : Transfers M former (sourceBounds names limits) (slice donorBody start front))
    (b : Transfers M former (sourceBounds names limits) (slice donorBody (start+front) last)) :
    Transfers M former (sourceBounds names limits) (slice donorBody start (front+last)) :=
  adjacent donorBody start front last ▸ append a b

private theorem entire_donor : slice donorBody 0 991 = donorBody := rfl
private theorem entire_target : slice targetBody 0 991 = targetBody := rfl

theorem correspondence : ProgramCorrespondence names donorBody targetBody := by
  have combined72 := Part0.correspondence
  have combined144 := join_adjacent 0 72 72 combined72 Part72.correspondence
  have combined216 := join_adjacent 0 144 72 combined144 Part144.correspondence
  have combined288 := join_adjacent 0 216 72 combined216 Part216.correspondence
  have combined360 := join_adjacent 0 288 72 combined288 Part288.correspondence
  have combined432 := join_adjacent 0 360 72 combined360 Part360.correspondence
  have combined504 := join_adjacent 0 432 72 combined432 Part432.correspondence
  have combined576 := join_adjacent 0 504 72 combined504 Part504.correspondence
  have combined648 := join_adjacent 0 576 72 combined576 Part576.correspondence
  have combined720 := join_adjacent 0 648 72 combined648 Part648.correspondence
  have combined792 := join_adjacent 0 720 72 combined720 Part720.correspondence
  have combined864 := join_adjacent 0 792 72 combined792 Part792.correspondence
  have combined936 := join_adjacent 0 864 72 combined864 Part864.correspondence
  have combined991 := join_adjacent 0 936 55 combined936 Part936.correspondence
  exact entire_donor ▸ entire_target ▸ combined991

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) donorBody := by
  have combined72 := Part0.bounded M
  have combined144 := bound_adjacent M 0 72 72 combined72 (Part72.bounded M)
  have combined216 := bound_adjacent M 0 144 72 combined144 (Part144.bounded M)
  have combined288 := bound_adjacent M 0 216 72 combined216 (Part216.bounded M)
  have combined360 := bound_adjacent M 0 288 72 combined288 (Part288.bounded M)
  have combined432 := bound_adjacent M 0 360 72 combined360 (Part360.bounded M)
  have combined504 := bound_adjacent M 0 432 72 combined432 (Part432.bounded M)
  have combined576 := bound_adjacent M 0 504 72 combined504 (Part504.bounded M)
  have combined648 := bound_adjacent M 0 576 72 combined576 (Part576.bounded M)
  have combined720 := bound_adjacent M 0 648 72 combined648 (Part648.bounded M)
  have combined792 := bound_adjacent M 0 720 72 combined720 (Part720.bounded M)
  have combined864 := bound_adjacent M 0 792 72 combined792 (Part792.bounded M)
  have combined936 := bound_adjacent M 0 864 72 combined864 (Part864.bounded M)
  have combined991 := bound_adjacent M 0 936 55 combined936 (Part936.bounded M)
  exact entire_donor ▸ combined991

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former donorBody (relabel names.symm s) t) :
    Trace M limits targetBody s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) ran

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.CandidatePair
