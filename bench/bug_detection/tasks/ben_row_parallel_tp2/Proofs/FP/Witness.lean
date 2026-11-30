import bench.bug_detection.tasks.ben_row_parallel_tp2.Proofs.FP.Outputs
import bench.bug_detection.tasks.ben_row_parallel_tp2.Proofs.FP.Safety
namespace VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph (value16 value32 xWord wWord biasWord productWord biasedWord oneWord nextWord candidate_round)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def io (α : Type) := VeriTile.Bench.BugDetection.ben_row_parallel_tp2.IO.FP.io α
def admissible {α : Type} := @VeriTile.Bench.BugDetection.ben_row_parallel_tp2.IO.FP.admissible α
def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource 16 2048 else originalSource 16 2048

def xPayload (offset : Nat) := value16 (Word.xRaw offset)
def wPayload (offset : Nat) := value16 (Word.wRaw offset)
def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))
  · exact fun j=>xPayload j.1.val
  · exact fun j=>wPayload j.1.val

def witnessState : State Carrier where
  mem := fun q offset=>Cell.mk .bf16
    (if q="x" then xPayload offset else if q="weight" then wPayload offset else value16 (FP.Value.zero .bf16))
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun d _ _=>defaultValue d

def witnessBounds (q : RegionName) : Nat := if q∈(io Carrier).buffers then 4194304 else 0

theorem original_instance : VeriTile.Bench.BugDetection.ben_row_parallel_tp2.Kernels.original=source Bool.false := by rfl
theorem candidate_instance : VeriTile.Bench.BugDetection.ben_row_parallel_tp2.Kernels.candidate=source Bool.true := by rfl

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j < witnessBounds "x"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "x"=4194304 := by simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_row_parallel_tp2.IO.FP.io,VeriTile.Bench.BugDetection.ben_row_parallel_tp2.IO.core]
      rw [bound]
      have hj := j.1.isLt
      omega
    · change TileIndex [4194304] at j
      change TileShape.linearIndex [4194304] j < witnessBounds "weight"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.BugDetection.ben_row_parallel_tp2.IO.FP.io,VeriTile.Bench.BugDetection.ben_row_parallel_tp2.IO.core] using j.1.isLt
  · intro o j active
    fin_cases o
    change TileIndex [32768] at j
    change TileShape.linearIndex [32768] j < witnessBounds "out"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    have bound : witnessBounds "out"=4194304 := by simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_row_parallel_tp2.IO.FP.io,VeriTile.Bench.BugDetection.ben_row_parallel_tp2.IO.core]
    rw [bound]
    have hj := j.1.isLt
    omega
  · intro k j active
    fin_cases k
    change TileIndex [32768] at j
    change TileShape.linearIndex [32768] j < witnessBounds "partial"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    have bound : witnessBounds "partial"=4194304 := by simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_row_parallel_tp2.IO.FP.io,VeriTile.Bench.BugDetection.ben_row_parallel_tp2.IO.core]
    rw [bound]
    have hj := j.1.isLt
    omega

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i
  · change Cell.mk .bf16 (xPayload (TileShape.linearIndex [32768] j))=Cell.mk .bf16 (xPayload j.1.val)
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change Cell.mk .bf16 (wPayload (TileShape.linearIndex [4194304] j))=Cell.mk .bf16 (wPayload j.1.val)
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem witness_a (width start : Nat) (k : Fin width) :
    aValues witnessState.mem 16 width start ((0 : Fin 16),k,PUnit.unit)=value16 (Word.xRaw (k.val+start)) := by
  simp [aValues,Generic.aValues,witnessState,xPayload,Cell.read_same]
theorem witness_b (width start : Nat) (k : Fin width) :
    bValues witnessState.mem 2048 width start (k,(0 : Fin 2048),PUnit.unit)=value16 (Word.wRaw (k.val+start)) := by
  simp [bValues,Generic.bValues,witnessState,wPayload,Cell.read_same]

theorem witness_dot (rest : Algebra Carrier) (width start : Nat) :
    dotValues rest witnessState.mem 16 2048 width start ((0 : Fin 16),(0 : Fin 2048),PUnit.unit)=
      value32 (Word.wordDot width (fun k=>Word.xRaw (k.val+start)) (fun k=>Word.wRaw (k.val+start))) :=
  Word.ordered_words rest (aValues witnessState.mem 16 width start) (bValues witnessState.mem 2048 width start)
    (0 : Fin 16) (0 : Fin 2048) _ _ (witness_a width start) (witness_b width start)

theorem witness_partial_dot (rest : Algebra Carrier) :
    dotValues rest (partialMem rest witnessState 16 2048) 16 2048 1024 1024
      ((0 : Fin 16),(0 : Fin 2048),PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue biasWord) := by
  have unchanged := congrFun (partial_dot rest witnessState 16 2048 1024 1024)
    ((0 : Fin 16),(0 : Fin 2048),PUnit.unit)
  have h := witness_dot rest 1024 1024
  have numeric := Word.word_second
  exact unchanged.trans (h.trans (congrArg value32 numeric))

theorem narrow_product : FP.cast .bf16 .ieeeValue productWord=oneWord := by decide +kernel
theorem narrow_bias : FP.cast .bf16 .ieeeValue (FP.cast .fp32 .ieeeValue biasWord)=biasWord := by decide +kernel
theorem add_one_bias : FP.add .ieeeValue oneWord biasWord=oneWord := by
  simpa only [narrow_product] using VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.original_round

theorem full_dot (rest : Algebra Carrier) :
    dotValues rest witnessState.mem 16 2048 2048 0 ((0 : Fin 16),(0 : Fin 2048),PUnit.unit)=value32 biasedWord := by
  have x : (fun k : Fin 2048=>Word.xRaw (k.val+0))=(fun k=>Word.xRaw k.val) := by funext k; rw [Nat.add_zero]
  have w : (fun k : Fin 2048=>Word.wRaw (k.val+0))=(fun k=>Word.wRaw k.val) := by funext k; rw [Nat.add_zero]
  have numeric := (congrArg₂ (Word.wordDot 2048) x w).trans Word.word_full
  exact (witness_dot rest 2048 0).trans (congrArg value32 numeric)

theorem first_dot (rest : Algebra Carrier) :
    dotValues rest witnessState.mem 16 2048 1024 0 ((0 : Fin 16),(0 : Fin 2048),PUnit.unit)=value32 productWord := by
  have x : (fun k : Fin 1024=>Word.xRaw (k.val+0))=(fun k=>Word.xRaw k.val) := by funext k; rw [Nat.add_zero]
  have w : (fun k : Fin 1024=>Word.wRaw (k.val+0))=(fun k=>Word.wRaw k.val) := by funext k; rw [Nat.add_zero]
  have numeric := (congrArg₂ (Word.wordDot 1024) x w).trans Word.word_first
  exact (witness_dot rest 1024 0).trans (congrArg value32 numeric)

theorem original_output (rest : Algebra Carrier) :
    (originalExecution rest 16 2048 witnessState).val.mem "out" 0=Cell.mk .bf16 (value16 nextWord) := by
  have narrowed : (model rest).cast none .fp32 .bf16 (value32 biasedWord)=value16 nextWord := by
    change value16 (FP.cast .bf16 .ieeeValue biasedWord)=value16 nextWord
    exact congrArg value16 candidate_round
  have scalar := (congrArg ((model rest).cast none .fp32 .bf16) (full_dot rest)).trans narrowed
  exact (original_zero rest witnessState).trans (congrArg (Cell.mk .bf16) scalar)

theorem candidate_output (rest : Algebra Carrier) :
    (candidateExecution rest 16 2048 witnessState).val.mem "out" 0=Cell.mk .bf16 (value16 oneWord) := by
  have firstNarrowed : (model rest).cast none .fp32 .bf16 (value32 productWord)=value16 oneWord := by
    change value16 (FP.cast .bf16 .ieeeValue productWord)=value16 oneWord
    exact congrArg value16 narrow_product
  have secondNarrowed : (model rest).cast none .fp32 .bf16 (value32 (FP.cast .fp32 .ieeeValue biasWord))=value16 biasWord := by
    change value16 (FP.cast .bf16 .ieeeValue (FP.cast .fp32 .ieeeValue biasWord))=value16 biasWord
    exact congrArg value16 narrow_bias
  have firstCast := (congrArg ((model rest).cast none .fp32 .bf16) (first_dot rest)).trans firstNarrowed
  have secondCast := (congrArg ((model rest).cast none .fp32 .bf16) (witness_partial_dot rest)).trans secondNarrowed
  have partialCell := congrArg (Cell.read .bf16) (partial_zero rest witnessState)
  have partialValue := partialCell.trans (Cell.read_same .bf16 _)
  have inputs := congrArg₂ ((model rest).binary none .bf16 .add) (partialValue.trans firstCast) secondCast
  have added : (model rest).binary none .bf16 .add (value16 oneWord) (value16 biasWord)=value16 oneWord := by
    change value16 (FP.add .ieeeValue oneWord biasWord)=value16 oneWord
    exact congrArg value16 add_one_bias
  exact (candidate_zero rest witnessState).trans (congrArg (Cell.mk .bf16) (inputs.trans added))
#axiomsClean full_dot
#axiomsClean first_dot
#axiomsClean original_instance
#axiomsClean candidate_instance
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean witness_a
#axiomsClean witness_b
#axiomsClean witness_dot
#axiomsClean witness_partial_dot
#axiomsClean narrow_product
#axiomsClean narrow_bias
#axiomsClean add_one_bias
#axiomsClean original_output
#axiomsClean candidate_output
end
end VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph
