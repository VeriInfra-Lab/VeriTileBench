import bench.bug_detection.tasks.ben_bias_addmm.Proofs.FP.Outputs
import bench.bug_detection.tasks.ben_bias_addmm.Proofs.FP.Numerics
import bench.bug_detection.tasks.ben_bias_addmm.Proofs.FP.Safety
namespace VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def io (α : Type) := VeriTile.Bench.BugDetection.ben_bias_addmm.IO.FP.io α
def admissible {α : Type} := @VeriTile.Bench.BugDetection.ben_bias_addmm.IO.FP.admissible α
def source (candidate : Bool) : ComputeKernel :=
  if candidate then candidateSource 16 2048 2048 else originalSource 16 2048 2048

def xPayload (offset : Nat) := value16 (if offset=0 then xWord else FP.Value.zero .bf16)
def wPayload (offset : Nat) := value16 (if offset=0 then wWord else FP.Value.zero .bf16)
def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun j=>xPayload j.1.val
  · exact fun j=>wPayload j.1.val
  · exact fun _=>value16 biasWord

def witnessState : State Carrier where
  mem := fun q offset=>Cell.mk .bf16
    (if q="x" then xPayload offset else if q="weight" then wPayload offset
      else if q="bias" then value16 biasWord else value16 (FP.Value.zero .bf16))
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun d _ _=>defaultValue d

def witnessBounds (q : RegionName) : Nat := if q∈(io Carrier).buffers then 4194304 else 0

theorem original_instance : VeriTile.Bench.BugDetection.ben_bias_addmm.Kernels.original=source Bool.false := by rfl
theorem candidate_instance : VeriTile.Bench.BugDetection.ben_bias_addmm.Kernels.candidate=source Bool.true := by rfl

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j < witnessBounds "x"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "x"=4194304 := by simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.FP.io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.core]
      rw [bound]
      have hj := j.1.isLt
      omega
    · change TileIndex [4194304] at j
      change TileShape.linearIndex [4194304] j < witnessBounds "weight"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.FP.io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.core] using j.1.isLt
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j < witnessBounds "bias"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "bias"=4194304 := by simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.FP.io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.core]
      rw [bound]
      have hj := j.1.isLt
      omega
  · intro o j active
    fin_cases o
    change TileIndex [32768] at j
    change TileShape.linearIndex [32768] j < witnessBounds "out"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    have bound : witnessBounds "out"=4194304 := by simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.FP.io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.core]
    rw [bound]
    have hj := j.1.isLt
    omega
  · intro k j active
    fin_cases k

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i
  · change Cell.mk .bf16 (xPayload (TileShape.linearIndex [32768] j))=Cell.mk .bf16 (xPayload j.1.val)
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change Cell.mk .bf16 (wPayload (TileShape.linearIndex [4194304] j))=Cell.mk .bf16 (wPayload j.1.val)
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change Cell.mk .bf16 (value16 biasWord)=Cell.mk .bf16 (value16 biasWord)
    rfl

theorem witness_a (k : Fin 2048) :
    aValues witnessState 16 2048 ((0 : Fin 16),k,PUnit.unit)=
      value16 (if k.val=0 then xWord else FP.Value.zero .bf16) := by
  simp [aValues,witnessState,xPayload,Cell.read_same]
theorem witness_b (k : Fin 2048) :
    bValues witnessState 2048 2048 (k,(0 : Fin 2048),PUnit.unit)=
      value16 (if k.val=0 then wWord else FP.Value.zero .bf16) := by
  simp [bValues,witnessState,wPayload,Cell.read_same]

theorem original_output (rest : Algebra Carrier) :
    (originalExecution rest 16 2048 2048 witnessState).val.mem "out" 0=Cell.mk .bf16 (value16 oneWord) := by
  rw [original_at_zero rest 16 2048 2048 (by decide)]
  have dot := ordered_dot rest (aValues witnessState 16 2048) (bValues witnessState 2048 2048)
    (0 : Fin 16) (0 : Fin 2048) witness_a witness_b
  change dotValues rest witnessState 16 2048 2048 ((0 : Fin 16),(0 : Fin 2048),PUnit.unit)=value32 productWord at dot
  change Cell.mk .bf16 ((model rest).binary none .bf16 .add
    ((model rest).cast none .fp32 .bf16 (dotValues rest witnessState 16 2048 2048 ((0 : Fin 16),(0 : Fin 2048),PUnit.unit)))
    (value16 biasWord))=Cell.mk .bf16 (value16 oneWord)
  rw [dot]
  change Cell.mk .bf16 (value16 (FP.add .ieeeValue (FP.cast .bf16 .ieeeValue productWord) biasWord))=Cell.mk .bf16 (value16 oneWord)
  rw [original_round]

theorem candidate_output (rest : Algebra Carrier) :
    (candidateExecution rest 16 2048 2048 witnessState).val.mem "out" 0=Cell.mk .bf16 (value16 nextWord) := by
  rw [candidate_at_zero rest 16 2048 2048 (by decide)]
  have dot := ordered_acc_dot rest (aValues witnessState 16 2048) (bValues witnessState 2048 2048)
    (fun i=>(model rest).cast (some .fp32) .bf16 .real (Cell.read .bf16 (witnessState.mem "bias" i.2.1.val)))
    (0 : Fin 16) (0 : Fin 2048) witness_a witness_b (by rfl)
  change accDotValues rest witnessState 16 2048 2048 ((0 : Fin 16),(0 : Fin 2048),PUnit.unit)=value32 biasedWord at dot
  change Cell.mk .bf16 ((model rest).cast none .real .bf16
    (accDotValues rest witnessState 16 2048 2048 ((0 : Fin 16),(0 : Fin 2048),PUnit.unit)))=Cell.mk .bf16 (value16 nextWord)
  rw [dot]
  change Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue biasedWord))=Cell.mk .bf16 (value16 nextWord)
  rw [candidate_round]

theorem output_distinct : Cell.mk .bf16 (value16 oneWord)≠Cell.mk .bf16 (value16 nextWord)  := by
  intro equal
  have words := congrArg (fun c : Cell Carrier=>(Cell.read .bf16 c).1.bits.toNat) equal
  change 0x3f80=0x3f81 at words
  omega
#axiomsClean original_instance
#axiomsClean candidate_instance
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean witness_a
#axiomsClean witness_b
#axiomsClean original_output
#axiomsClean candidate_output
#axiomsClean output_distinct
end
end VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph
