import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceMiddleSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKeySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 22000000
attribute [local irreducible] Transfers

abbrev names := local_mla_fa4_absorb_sink_dsink.ReferenceMiddleSource.names
private abbrev donor := local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody
private abbrev former := local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev limits := WitnessInput.bounds
private abbrev slice (body : List ComputeStmt) (start count : Nat) := (body.drop start).take count

private def ports : List RegionName :=
  ["input0", "vadd_3", "vmean_1", "vmm_2", "vmul_10",
   "vmul_9", "vpow_2", "vrsqrt_1", "vto_copy_18", "vto_copy_19",
   "vto_copy_3", "vto_copy_4"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have matching : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matching r present)

private theorem append {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

private theorem source0 :
    ProgramCorrespondence names (slice donor 146 8) (slice target 156 8) := by
  prove_reduction_correspondence

private theorem caps0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 146 8) := by
  prove_bound_transfer capacity
private theorem source1 :
    ProgramCorrespondence names (slice donor 154 10) (slice target 164 10) := by
  prove_reduction_correspondence

private theorem caps1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 154 10) := by
  prove_bound_transfer capacity
private theorem source2 :
    ProgramCorrespondence names (slice donor 164 11) (slice target 174 11) := by
  prove_reduction_correspondence

private theorem caps2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 164 11) := by
  prove_bound_transfer capacity
private theorem source3 :
    ProgramCorrespondence names (slice donor 175 10) (slice target 185 10) := by
  prove_reduction_correspondence

private theorem caps3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 175 10) := by
  prove_bound_transfer capacity
private theorem source4 :
    ProgramCorrespondence names (slice donor 185 10) (slice target 195 10) := by
  prove_reduction_correspondence

private theorem caps4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 185 10) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 146 8 ++ (slice donor 154 10 ++ (slice donor 164 11 ++ (slice donor 175 10 ++ (slice donor 185 10)))) = slice donor 146 49 := rfl

private theorem target_layout :
    slice target 156 8 ++ (slice target 164 10 ++ (slice target 174 11 ++ (slice target 185 10 ++ (slice target 195 10)))) = slice target 156 49 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 146 49) (slice target 156 49) := by
  rw [← donor_layout, ← target_layout]
  exact append (source0) (append (source1) (append (source2) (append (source3) (source4))))

private theorem caps (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 146 49) := by
  rw [← donor_layout]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (caps0 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (caps1 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (caps2 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (caps3 M) (caps4 M))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 146 49) (relabel names.symm s) t) :
    Trace M limits (slice target 156 49) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace _ _ _ _ (caps M) _ ran.safe)

#axiomsClean binding
#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKeySource
