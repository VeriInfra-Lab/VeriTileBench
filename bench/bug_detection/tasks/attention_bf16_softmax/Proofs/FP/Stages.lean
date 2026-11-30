import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Source
import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Model
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.GenericLoop
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.DotWords

namespace VeriTile.Triton.FP.BF16AttentionSoftmax
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier dotScalar dot_supported)
open VeriTile.Triton.FP.FiniteMaskAttention
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def dotOracle (rest : Algebra Carrier) : Generic.DotOracle :=
  fun a b => VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (dotScalar rest) .bf16 .bf16 [] a b

theorem dot_support (rest : Algebra Carrier) : Generic.DotSupport (model rest) (dotOracle rest) := by
  intro p m k n a b
  exact dot_supported rest p a b

abbrev Ready (rest : Algebra Carrier) (seq depth : Nat) (s : State Carrier) :=
  Generic.Ready (model rest) (dotOracle rest) (dot_support rest) seq depth s

abbrev setup (rest : Algebra Carrier) (seq depth : Nat) (s : State Carrier) :=
  Generic.setupExecution (model rest) (dotOracle rest) (dot_support rest) seq depth s

theorem setup_ready (rest : Algebra Carrier) (seq depth : Nat) (s : State Carrier) :
    Ready rest seq depth (setup rest seq depth s).val :=
  Generic.setup_ready (model rest) (dotOracle rest) (dot_support rest) seq depth s

def body (candidate : Bool) (heads seq depth : Nat) : List ComputeStmt :=
  if candidate then candidateBody heads seq depth else Generic.originalBody heads seq depth

def candidateStage (rest : Algebra Carrier) (heads seq depth head : Nat) (positive : 0<seq)
    (initial : State Carrier) (ready : Ready rest seq depth initial) :
    {final : State Carrier // run (model rest) (candidateBody heads seq depth)
      (initial.setReg "head" .nat [] (fun _=>head))=some final} := by
  have supported := dot_support rest
  unfold Generic.DotSupport at supported
  refine ⟨?_,?_⟩
  swap
  simp [candidateBody,candidateSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,supported,ready.r,ready.j,ready.h,
    ready.scale,TileShape.axisDim,positive,sum_supported]
  rfl

def runBody (rest : Algebra Carrier) (candidate : Bool) (heads seq depth head : Nat) (positive : 0<seq)
    (initial : State Carrier) (ready : Ready rest seq depth initial) :
    {final : State Carrier // run (model rest) (body candidate heads seq depth)
      (initial.setReg "head" .nat [] (fun _=>head))=some final} := by
  cases candidate
  · exact Generic.originalBodyExecution (model rest) (dotOracle rest) (dot_support rest)
      heads seq depth head positive initial ready.r ready.j ready.h ready.scale
  · exact candidateStage rest heads seq depth head positive initial ready

theorem body_ready (rest : Algebra Carrier) (candidate : Bool) (heads seq depth head : Nat) (positive : 0<seq)
    (initial : State Carrier) (ready : Ready rest seq depth initial) :
    Ready rest seq depth (runBody rest candidate heads seq depth head positive initial ready).val := by
  cases candidate
  · exact Generic.body_ready (model rest) (dotOracle rest) (dot_support rest) Bool.false
      heads seq depth head positive initial ready
  · constructor <;> simp [runBody,candidateStage,State.scatter_regs,State.setReg,ready.r,ready.j,ready.h,ready.scale]

theorem source_split (candidate : Bool) (heads seq depth : Nat) :
    (source candidate heads seq depth).surfaceBody=(Generic.setupSource seq depth).surfaceBody++
      [.forRangeDyn "head" (.constNat 0) (.constNat heads) (.constNat 1) (body candidate heads seq depth)] := by
  cases candidate <;> rfl

#axiomsClean candidateStage
#axiomsClean body_ready
#axiomsClean source_split
end
end VeriTile.Triton.FP.BF16AttentionSoftmax
