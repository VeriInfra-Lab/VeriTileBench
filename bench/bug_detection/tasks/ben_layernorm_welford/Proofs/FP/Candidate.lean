import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Source
import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Words
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.LayerNormWelford
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

structure SampleMemory (s : State Carrier) : Prop where
  data : ∀ n, s.mem "x" n=Cell.mk .bf16 (value16 large16)
  weights : ∀ n, s.mem "weight" n=Cell.mk .real (value32 one32)
  bias : ∀ n, s.mem "bias" n=Cell.mk .real (value32 zero32)

structure SampleRegisters (rows count : Nat) (s : State Carrier) : Prop where
  row : s.regs .nat [rows] "r"=some (fun i=>i.1.val)
  column : s.regs .nat [2048] "j"=some (fun i=>i.1.val)
  chunkColumn : s.regs .nat [256] "k"=some (fun i=>i.1.val)
  weight : s.regs .real [2048] "w"=some (fun _=>value32 one32)
  countValue : s.regs .nat [] "count"=some (fun _=>count)
  mean : s.regs .real [rows,1] "mean"=some (fun _=>value32 large32)
  squaredDeviation : s.regs .real [rows,1] "m2"=some (fun _=>value32 zero32)

def initialStage (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidatePrefix rows) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidatePrefix,candidateRows,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv] <;> rfl

def iterate (rest : Algebra Carrier) (rows count chunk : Nat) (s : State Carrier)
    (fixed : SampleRegisters rows count s) :
    {t : State Carrier // run (model rest) (candidateIteration rows)
      (s.setReg "chunk" .nat [] (fun _=>chunk))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateIteration,candidateRows,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,fixed.row,fixed.chunkColumn,fixed.countValue,fixed.mean,fixed.squaredDeviation] <;> rfl

def finish (rest : Algebra Carrier) (rows count : Nat) (s : State Carrier)
    (fixed : SampleRegisters rows count s) :
    {t : State Carrier // run (model rest) (candidateSuffix rows) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateSuffix,candidateRows,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,fixed.row,fixed.column,fixed.weight,fixed.countValue,fixed.mean,fixed.squaredDeviation] <;> rfl

end
end VeriTile.Triton.FP.LayerNormWelford
