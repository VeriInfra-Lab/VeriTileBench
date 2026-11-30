import bench.bug_detection.tasks.ben_kv_cache_decode.Proofs.FP.Source
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientWords
import bench.bug_detection.tasks.ben_kv_cache_decode.IO
namespace VeriTile.Bench.BugDetection.ben_kv_cache_decode.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.TEMlaPair (queryWord)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000

abbrev interface := IO.FP.io Carrier

def qWord (offset : Nat) : FP.Value .bf16 := queryWord (offset%128)
def kWord (offset : Nat) : FP.Value .bf16 := if offset/128%32=0 then zero16 else one16

def memory (r : RegionName) (i : Nat) : Cell Carrier :=
  Cell.mk .bf16 (value16 (if r="q" then qWord i else if r="k" then kWord i else one16))

def initial : State Carrier where
  mem := memory
  regs := fun _ _ _=>none
  pids := fun _=>0
  numPids := fun _=>1
  undef := fun dtype _ _=>defaultValue dtype

def bounds (r : RegionName) : Nat := if r ∈ interface.buffers then 65536 else 0

def vals : interface.Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun j=>value16 (qWord j.1.val)
  · exact fun j=>value16 (kWord j.1.val)
  · exact fun _=>value16 one16

theorem inputs : interface.InputCells vals initial := by
  intro i j _
  fin_cases i
  · change initial.mem "q" (TileShape.linearIndex [65536] j)=Cell.mk .bf16 (value16 (qWord j.1.val))
    simp [initial,memory,TileShape.linearIndex,TileShape.product]
  · change initial.mem "k" (TileShape.linearIndex [65536] j)=Cell.mk .bf16 (value16 (kWord j.1.val))
    simp [initial,memory,TileShape.linearIndex,TileShape.product]
  · rfl

private theorem inputFits (i : Fin interface.inputs.length) :
    TileShape.product interface.inputs[i].shape ≤ bounds interface.inputs[i].buf := by
  fin_cases i <;> decide +kernel
private theorem outputFits (o : Fin interface.outputs.length) :
    TileShape.product interface.outputs[o].shape ≤ bounds interface.outputs[o].buf := by
  fin_cases o <;> decide +kernel

theorem bounded : interface.InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r absent
    simp only [bounds,if_neg absent]
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (inputFits i)
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (outputFits i)
  · intro i
    exact Fin.elim0 i

theorem q_at (i : Nat) : (initial.mem "q" i).read .bf16=value16 (qWord i) := rfl
theorem k_at (i : Nat) : (initial.mem "k" i).read .bf16=value16 (kWord i) := rfl
theorem v_at (i : Nat) : (initial.mem "v" i).read .bf16=value16 one16 := rfl

#axiomsClean inputs
#axiomsClean bounded
end
end VeriTile.Bench.BugDetection.ben_kv_cache_decode.FPWitness
