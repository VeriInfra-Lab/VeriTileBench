import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.WitnessIO
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.FinalOriginal
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.FinalCandidate

namespace VeriTile.Bench.PretrainKernels.local_mlp_dx
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.MLPBackwardDX
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

namespace FPWitness

private theorem attach {M : Algebra Carrier} (kernel : ComputeKernel) (s t : State Carrier)
    (starts : (⟨kernel,M,[],Bool.false,fun _=>0,fun _=>Bool.true,none⟩ : Invocation Carrier).initial s=s)
    (safe : Safety.traceSafeList M bounds kernel.surfaceBody s)
    (executes : run M kernel.surfaceBody s=some t) :
    ScheduleSafe bounds [{kernel:=kernel,backend:=M,pids:=fun _=>0}] s ∧
    runSchedule [{kernel:=kernel,backend:=M,pids:=fun _=>0}] s=some t := by
  exact ⟨by simpa only [scheduleSafe_singleton,Invocation.Safe,TraceSafe,starts] using safe,
    by simpa only [runSchedule_singleton,Invocation.run, FP.Structural.exec, starts] using executes⟩

attribute [local irreducible] traceOriginal traceCandidate in
theorem runs (rest : Algebra Carrier) :
    ∃ left right,
      ScheduleSafe bounds
        [{kernel:=Kernels.original,backend:=profile (witnessRest rest),pids:=fun _=>0}] initialState ∧
      ScheduleSafe bounds
        [{kernel:=Kernels.candidate,backend:=profile (witnessRest rest),pids:=fun _=>0}] initialState ∧
      runSchedule [{kernel:=Kernels.original,backend:=profile (witnessRest rest),pids:=fun _=>0}]
        initialState=some left ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=profile (witnessRest rest),pids:=fun _=>0}]
        initialState=some right ∧
      left.mem "out" 1=Cell.mk .bf16 (value16 oldWord) ∧
      right.mem "out" 1=Cell.mk .bf16 (value16 newWord) := by
  let actual := witnessRest rest
  let left := traceOriginal actual initialState
  let right := traceCandidate actual initialState
  have safeLeft := traceSafeOriginal actual initialState left bounds
    (show 12582912≤bounds "parameter0" by decide +kernel)
    (show 12582912≤bounds "vmul" by decide +kernel)
    (show 12582912≤bounds "parameter1" by decide +kernel)
    (show 12582912≤bounds "vmul_1" by decide +kernel)
    (show 12582912≤bounds "parameter2" by decide +kernel)
    (show 12582912≤bounds "vmul_2" by decide +kernel)
    (show 524288≤bounds "input0" by decide +kernel)
    (show 1572864≤bounds "vmm" by decide +kernel)
    (show 1572864≤bounds "vmm_1" by decide +kernel)
    (show 1572864≤bounds "vto_copy" by decide +kernel)
    (show 1572864≤bounds "vsilu" by decide +kernel)
    (show 1572864≤bounds "vto_copy_1" by decide +kernel)
    (show 524288≤bounds "input1" by decide +kernel)
    (show 1572864≤bounds "vmm_3" by decide +kernel)
    (show 1572864≤bounds "vto_copy_3" by decide +kernel)
    (show 1572864≤bounds "vmul_4" by decide +kernel)
    (show 1572864≤bounds "vmul_5" by decide +kernel)
    (show 1572864≤bounds "vto_copy_4" by decide +kernel)
    (show 1572864≤bounds "vsilu_backward" by decide +kernel)
    (show 1572864≤bounds "vto_copy_5" by decide +kernel)
    (show 524288≤bounds "vmm_4" by decide +kernel)
    (show 524288≤bounds "vmm_5" by decide +kernel)
    (show 524288≤bounds "vadd" by decide +kernel)
    (show 524288≤bounds "out" by decide +kernel)
  have safeRight := traceSafeCandidate actual initialState right bounds
    (show 12582912≤bounds "parameter0" by decide +kernel)
    (show 12582912≤bounds "candidate_vmul" by decide +kernel)
    (show 12582912≤bounds "parameter1" by decide +kernel)
    (show 12582912≤bounds "candidate_vmul_1" by decide +kernel)
    (show 12582912≤bounds "parameter2" by decide +kernel)
    (show 12582912≤bounds "candidate_vmul_2" by decide +kernel)
    (show 25165824≤bounds "candidate_vcat" by decide +kernel)
    (show 524288≤bounds "input0" by decide +kernel)
    (show 3145728≤bounds "candidate_vmm" by decide +kernel)
    (show 1572864≤bounds "candidate_vto_copy" by decide +kernel)
    (show 1572864≤bounds "candidate_vsilu" by decide +kernel)
    (show 1572864≤bounds "candidate_vto_copy_1" by decide +kernel)
    (show 524288≤bounds "input1" by decide +kernel)
    (show 1572864≤bounds "candidate_vmm_2" by decide +kernel)
    (show 1572864≤bounds "candidate_vto_copy_3" by decide +kernel)
    (show 1572864≤bounds "candidate_vmul_4" by decide +kernel)
    (show 1572864≤bounds "candidate_vmul_5" by decide +kernel)
    (show 1572864≤bounds "candidate_vto_copy_4" by decide +kernel)
    (show 1572864≤bounds "candidate_vsilu_backward" by decide +kernel)
    (show 1572864≤bounds "candidate_vto_copy_5" by decide +kernel)
    (show 3145728≤bounds "candidate_vcat_1" by decide +kernel)
    (show 524288≤bounds "candidate_vmm_3" by decide +kernel)
    (show 524288≤bounds "out" by decide +kernel)
  have l := attach Kernels.original initialState left.s18 (by rfl) safeLeft (runOriginal actual initialState left)
  have r := attach Kernels.candidate initialState right.s17 (by rfl) safeRight (runCandidate actual initialState right)
  exact ⟨left.s18,right.s17,l.1,r.1,l.2,r.2,witnessOriginal rest left,witnessCandidate rest right⟩

#axiomsClean runs
end FPWitness
end
end VeriTile.Bench.PretrainKernels.local_mlp_dx
