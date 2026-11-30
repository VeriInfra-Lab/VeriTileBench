import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Stages
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.GenericReadback
import bench.support.FP.SiluExpansion

namespace VeriTile.Triton.FP.BF16AttentionSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.FiniteMaskAttention
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 2600

def loop (rest : Algebra Carrier) (candidate : Bool) (heads seq depth start count : Nat) (positive : 0<seq)
    (initial : State Carrier) (ready : Ready rest seq depth initial) :
    {final : State Carrier // range (model rest) "head" start (start+count) 1 (body candidate heads seq depth) initial=some final ∧
      Ready rest seq depth final} := by
  induction count generalizing start initial with
  | zero => exact ⟨initial,by simp [range],ready⟩
  | succ n ih =>
    let next := runBody rest candidate heads seq depth start positive initial ready
    let tail := ih (start+1) next.val (body_ready rest candidate heads seq depth start positive initial ready)
    refine ⟨tail.val,?_,tail.property.2⟩
    have active : start<start+(n+1) := by omega
    have sameStop : start+(n+1)=(start+1)+n := by omega
    rw [range.eq_1]
    simp only [show (1:Nat)≠0 by decide,active,↓reduceIte,next.property,Option.bind_some]
    simpa only [sameStop] using tail.property.1

def execution (rest : Algebra Carrier) (candidate : Bool) (heads seq depth : Nat) (positive : 0<seq) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (source candidate heads seq depth).surfaceBody initial=some final} := by
  let started := setup rest seq depth initial
  let finish := loop rest candidate heads seq depth 0 heads positive started.val (setup_ready rest seq depth initial)
  refine ⟨finish.val,?_⟩
  rw [source_split,run_append]
  simp only [started.property,Option.bind_some]
  simpa [run,step,evalOp_unfold] using finish.property.1

def candidateScores (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (seq depth head : Nat) :
    Values Carrier .bf16 [seq,seq] :=
  let M := model rest
  let projected := dotOracle rest (Generic.qValues mem seq depth head) (Generic.kValues mem seq depth (head/2))
  fun i =>
    let scaled := M.cast none .bf16 .bf16 (M.binary (some .fp32) .bf16 .mul
      (M.cast none .fp32 .bf16 (projected (i.1,i.2.1,PUnit.unit)))
      (M.cast (some .fp32) .real .bf16 (Generic.scale M (dotOracle rest) (dot_support rest))))
    M.cast none .real .bf16
      (if i.1 < i.2.1 then M.negInf else M.cast (some .fp32) .bf16 .real scaled)

def candidateExp (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (seq depth head : Nat) :
    Values Carrier .bf16 [seq,seq] :=
  let M := model rest
  let scores := candidateScores rest mem seq depth head
  let maximum := M.reduceMax (some .fp32) (shape:=[seq,seq]) 1 Bool.true
    (fun i => M.cast (some .fp32) .bf16 .real (scores i))
  fun i =>
    let top := M.cast none .real .bf16 (maximum (i.1,(0 : Fin 1),PUnit.unit))
    let centered := M.cast none .bf16 .bf16 (M.binary (some .fp32) .bf16 .sub (scores i) top)
    M.cast none .real .bf16 (M.unary (some .fp32) .exp (M.cast (some .fp32) .bf16 .real centered))

def candidateProbabilities (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (seq depth head : Nat) :
    Values Carrier .bf16 [seq,seq] :=
  let M := model rest
  let e := candidateExp rest mem seq depth head
  let total := sumBF (shape:=[seq,seq]) 1 Bool.true e
  fun i => M.cast none .bf16 .bf16 (M.cast none .real .bf16
    (M.binary (some .fp32) .real .div (M.cast (some .fp32) .bf16 .real (e i))
      (M.cast (some .fp32) .bf16 .real (total (i.1,(0 : Fin 1),PUnit.unit)))))

def resultValues (rest : Algebra Carrier) (candidate : Bool)
    (mem : RegionName → Nat → Cell Carrier) (seq depth head : Nat) : Values Carrier .bf16 [seq,depth] :=
  if candidate then
    fun i => (model rest).cast none .fp32 .bf16
      (dotOracle rest (candidateProbabilities rest mem seq depth head) (Generic.vValues mem seq depth (head/2)) i)
  else Generic.resultValues (model rest) (dotOracle rest) (dot_support rest) Bool.false mem seq depth head

theorem body_memory (rest : Algebra Carrier) (candidate : Bool) (heads seq depth head : Nat) (positive : 0<seq)
    (initial : State Carrier) (ready : Ready rest seq depth initial) :
    (runBody rest candidate heads seq depth head positive initial ready).val.mem =
      ((TileShape.allIndices [seq,depth]).foldl (fun s i=>s.write "out" (Generic.headOffset heads depth head i)
        (Cell.mk .bf16 (resultValues rest candidate initial.mem seq depth head i))) initial).mem := by
  cases candidate
  · exact Generic.body_memory (model rest) (dotOracle rest) (dot_support rest)
      Bool.false heads seq depth head positive initial ready
  · simp only [runBody,candidateStage]
    rw [FP.SiluExpansion.scatter_memory,FP.SiluExpansion.scatter_memory]
    simp only [resultValues,candidateProbabilities,candidateExp,candidateScores,Generic.qValues,Generic.kValues,
      Generic.vValues,Generic.headOffset,integralFloorDiv,Nat.div_one,ofFloat,toFloat,Broadcast.leftIndex,
      Broadcast.rightIndex,TileShape.insertAxisIndex,bop,Function.comp_apply,id_eq,if_true,Nat.add_zero]
    rfl

#axiomsClean loop
#axiomsClean execution
#axiomsClean body_memory
end
end VeriTile.Triton.FP.BF16AttentionSoftmax
